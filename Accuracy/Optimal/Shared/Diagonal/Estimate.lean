import Accuracy.Optimal.Shared.Diagonal.Probe

/-! # Projected and exceptional outputs of the accumulated insertion -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Diagonal
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript World PhysicalPlan
variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (F : Frames k K) (c e : Bit) (p : Trial K) (s : Fin q) (x y : Fin k)
  {P Q V W : CMatrix (Tape k q)} {H : ℝ}

variable (I : Finset (Fin q)) (t : Fin q)
    (h : S.Large) (g : S.Sector C a true 0 H P Q) (hH : 1 ≤ H)

abbrev stack (I : Finset (Fin q)) (t : Fin q) :=
  S.insertedA C a F c e (S.state C a F p) I t

abbrev goodPart (Q : CMatrix (Tape k q)) (v : Pair k → S.Evidence C a → ℂ)
    (l : Pair k) := S.takeTape C a true Q *ᵥ v l

include h g hH in
theorem probe_good {f : (Fin k → S.Evidence C a → ℂ) → ℝ} (hf : Probe S C a f) :
    (∑ x, f (fun y => goodPart S C a Q (stack S C a F c e p I t) (x,y))) ≤
      H*k*load q k * ∑ s ∈ I ∩ Finset.Iic t, f (base S C a F c e p s) := by
  obtain ⟨G,_,M,hm,he⟩ := hf
  let D := S.takeTape C a true Q
  let v i x := ∑ y, M i y *ᵥ stack S C a F c e p I t (x,y)
  simp only [he]
  rw [Finset.sum_comm,Finset.sum_comm (s := I ∩ Finset.Iic t),Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  let u r := ∑ y, M i y *ᵥ base S C a F c e p r y
  have hv (x : Fin k) : v i x = ∑ s ∈ I ∩ Finset.Iic t, J S C a c s x *ᵥ u s := by
    unfold v stack Setting.insertedA u
    simp only [Matrix.mulVec_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← J_base,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,far_J S C a c r x (hm i y)]
  have hw (x : Fin k) :
      (∑ y, M i y *ᵥ goodPart S C a Q (stack S C a F c e p I t) (x,y)) =
        D *ᵥ v i x := by
    unfold v D goodPart
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hm i y Q]
  simp only [hw]
  have hL := h.size.pos_load
  have hk := h.size.pos
  exact row (J S C a c) D (S.take_proj C a true g.good.after) (v i) u hv
    (by positivity : 0 < H*k*load q k) (cap S C a c _ g)

theorem positive {f : (Fin k → S.Evidence C a → ℂ) → ℝ} (hf : Probe S C a f)
    (v : Fin k → S.Evidence C a → ℂ) : 0 ≤ f v := by
  obtain ⟨G,_,M,_,he⟩ := hf
  rw [he]
  exact Finset.sum_nonneg fun _ _ => weight_nonneg _

theorem split_probe {f : (Fin k → S.Evidence C a → ℂ) → ℝ} (hf : Probe S C a f)
    (v : Pair k → S.Evidence C a → ℂ) (Q : CMatrix (Tape k q)) :
    (∑ x, f (fun y => v (x,y))) ≤
      2*((∑ x, f (fun y => goodPart S C a Q v (x,y))) +
        ∑ x, f (fun y => (1-S.takeTape C a true Q) *ᵥ v (x,y))) := by
  obtain ⟨G,_,M,_,he⟩ := hf
  simp only [he,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => ?_
  refine le_trans ?_ (weight_add_le _ _)
  rw [← Finset.sum_add_distrib]
  refine le_of_eq (congrArg weight (Finset.sum_congr rfl fun y _ => ?_))
  rw [← Matrix.mulVec_add,Matrix.sub_mulVec,Matrix.one_mulVec,goodPart]
  simp

include h g hH in
theorem probe_bound {f : (Fin k → S.Evidence C a → ℂ) → ℝ} (hf : Probe S C a f)
    (hr : ∀ u, f u ≤ 2*k* ∑ y, weight (u y)) :
    (∑ x, f (fun y => stack S C a F c e p I t (x,y))) ≤
      2*(H*k*load q k * (∑ s ∈ I, f (base S C a F c e p s)) + 1) := by
  let v := stack S C a F c e p I t
  have hL := h.size.pos_load
  refine (split_probe S C a hf v Q).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · refine (probe_good S C a F c e p I t h g hH hf).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      fun _ _ _ => positive S C a hf _
  · let w (l : Pair k) := (1-S.takeTape C a true Q) *ᵥ v l
    refine (Finset.sum_le_sum fun x _ => hr (fun y => w (x,y))).trans ?_
    rw [← Finset.mul_sum]
    have hb := h.size.loss h.size.indices (by decide) (inserted_rare S C a F c e p t h g I)
    rw [Fintype.sum_prod_type] at hb
    have : (2:ℝ) ≤ 2*q := le_mul_of_one_le_right (by norm_num) h.size.slots
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg k))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => weight_nonneg _)) hb

end QuantumSwitch.Accuracy.Optimal.Shared.Diagonal
