import Accuracy.Optimal.Shared.Diagonal.Estimate

/-! # Summing a block of tested coincident rows -/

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

def rate (K : ℕ) (B H : ℝ) := 4*H*(H*price K B + 1)+2

theorem rate_one (K : ℕ) (B H : ℝ) (hH : 1 ≤ H) : 1 ≤ rate K B H := by
  have := price_nn K B
  unfold rate
  linarith only [show 0 ≤ 4*H*(H*price K B+1) from by positivity]

theorem tested (I : Finset (Fin q)) (h : S.Large)
    (g : S.Sector C a true 0 H P Q) (hH : 1 ≤ H)
    (f : Fin q → (Fin k → S.Evidence C a → ℂ) → ℝ)
    (hf : ∀ t, Probe S C a (f t)) (hr : ∀ t u, f t u ≤ 2*k * ∑ y, weight (u y))
    (Y : ℝ) (hY : 1 ≤ Y) (hs : ∀ s, (∑ t ∈ I, f t (base S C a F c e p s)) ≤
      2*(H*price K S.B + 1)*Y) :
    (∑ t ∈ I, ∑ x, f t (fun y => stack S C a F c e p I t (x,y))) ≤
      rate K S.B H*I.card*(k*load q k)*Y := by
  refine (Finset.sum_le_sum fun t _ =>
    probe_bound S C a F c e p I t h g hH (hf t) (hr t)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm]
  have hz := Finset.sum_le_sum (s := I) (fun s _ => hs s)
  have hL := h.size.pos_load
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hz (by positivity)) le_rfl) (by norm_num)) ?_
  rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  have h1 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h.size.base h.size.one) hY
  unfold rate
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg I.card)]

theorem ref_bill (I : Finset (Fin q)) (h : S.Large)
    (g : S.Sector C a false 1 H V W) (hH : 1 ≤ H) :
    (∑ t ∈ I, asRef S C a t (base S C a F c e p s)) ≤
      2*(H*price K S.B + 1)*(k*load q k) := by
  simp only [asRef,Setting.rPanel_B]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun y _ =>
    S.ref_budget C a h.size hH I g (by decide) (base_rare S C a F c e p s y h g)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hL := h.size.pos_load
  have hb := mul_le_mul_of_nonneg_left (base_budget S C a F c e p s) (by positivity :
    0 ≤ H*k*load q k)
  linarith only [hb,le_mul_of_one_le_right (Nat.cast_nonneg k) h.size.one]

theorem x_bill (I : Finset (Fin q)) (h : S.BlockBell C a) (hH : 1 ≤ H) :
    (∑ t ∈ I, testLine (S.Bline C a 0 t) (base S C a F c e p s)) ≤
      2*(H*price K S.B + 1)*((k:ℝ)^2+I.card) := by
  refine (h I _).trans ?_
  rw [mul_comm ((k:ℝ)^2+I.card)]
  refine mul_le_mul_of_nonneg_right ((base_budget S C a F c e p s).trans ?_) (by positivity)
  linarith [price_nn K S.B,le_mul_of_one_le_left (price_nn K S.B) hH]

end QuantumSwitch.Accuracy.Optimal.Shared.Diagonal
