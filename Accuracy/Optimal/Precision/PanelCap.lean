import Accuracy.Optimal.Precision.CappedTest
import Accuracy.Optimal.Precision.PanelRough

/-! # Charging exceptional weight to a first-row tail -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (onA : Bool) (D : Finset (Fin q)) {b : Bit}
  {P Q : CMatrix (Tape k q)} {A : ℝ}

omit [NeZero k] [NeZero K] in
theorem rough_total {f : Fin q → ℝ} {B : ℝ} (h : ∀ i, f i ≤ 2*k*B)
    (hb : 0 ≤ B) : (∑ i ∈ D, f i) ≤ 2*q*k*B := by
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ ≤ (q:ℝ) * (2*k*B) := by
      have hc : D.card ≤ q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      gcongr
    _ = _ := by ring

theorem ref_cap (g : GoodTape 1 A P Q) (ha : 0 ≤ A) (u : S.Evidence C a → ℂ) :
    (∑ t ∈ D, testReal (S.rPanel C a onA t) u) ≤
      2*(A * weight u + 2*q*k * weight ((1-S.takeTape C a onA P) *ᵥ u)) := by
  have h := g.cutoff ha (S.sheet C a onA) D (d := 2*q*k) u
  rw [internal_joint,public_ref] at h
  rw [← testReal_sum]
  refine h ?_ ?_
  · intro v
    rw [testReal_sum]
    exact Finset.sum_nonneg fun t _ => S.ref_nonneg C a t onA v
  · intro v
    rw [testReal_sum]
    exact rough_total D (fun t => S.ref_small C a t onA v) (weight_nonneg _)

theorem panel_cap (g : GoodTape b A P Q) (ha : 0 ≤ A)
    (v : Fin k → S.Evidence C a → ℂ) :
    (∑ t ∈ D, testLine (S.panel C a onA b t) v) ≤
      2*(A * ∑ y, weight (v y) +
        2*q*k * ∑ y, weight ((1-S.takeTape C a onA P) *ᵥ v y)) := by
  have h := g.cutoff ha (S.publicSlot C a onA) D (d := 2*q*k) (uncurry v)
  rw [public_joint,public_tape] at h
  simp only [line_public,weight_split] at h
  rw [weight_prod (uncurry v)] at h
  refine h ?_ ?_
  · intro u
    exact Finset.sum_nonneg fun t _ => S.panel_nonneg C a t onA b _
  · intro u
    rw [full_input]
    exact rough_total D (fun t => S.panel_small C a t onA b _) (Finset.sum_nonneg fun _ _ => weight_nonneg _)

theorem pair_cap (g : GoodTape b A P Q) (ha : 0 ≤ A)
    (v : Pair k → S.Evidence C a → ℂ) :
    (∑ t ∈ D, testPair (S.panel C a onA b t) v) ≤
      2*(A * ∑ y, weight (v y) +
        2*q*k * ∑ y, weight ((1-S.takeTape C a onA P) *ᵥ v y)) := by
  unfold testPair
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun x _ =>
    S.panel_cap C a onA D g ha (fun y => v (x,y)))).trans ?_
  simp only [Fintype.sum_prod_type,← Finset.mul_sum,Finset.sum_add_distrib]
  exact le_rfl

theorem ref_pair_cap (g : GoodTape 1 A P Q) (ha : 0 ≤ A)
    (v : Pair k → S.Evidence C a → ℂ) :
    (∑ t ∈ D, testRef (S.rPanel C a onA t) v) ≤
      2*(A * ∑ y, weight (v y) +
        2*q*k * ∑ y, weight ((1-S.takeTape C a onA P) *ᵥ v y)) := by
  unfold testRef
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun y _ =>
    S.ref_cap C a onA D g ha (v y))).trans ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  exact le_rfl

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
