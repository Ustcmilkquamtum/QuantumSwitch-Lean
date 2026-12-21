import Accuracy.Optimal.Precision.SlotScale
import Accuracy.Optimal.Precision.PairBoard

/-!
# Error bounds on the complement of the cutoff

Each finite sum below spends a fixed number of powers of the query
budget. The starting exponent is uniform in every circuit parameter.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {X : Type} [Fintype X] [DecidableEq X]
  {q n m : ℕ} {P Q : CMatrix X} {v w : X → ℂ}

def Rare (q n : ℕ) (P : CMatrix X) (v : X → ℂ) : Prop :=
  weight ((1-P) *ᵥ v) ≤ ((q:ℝ)^n)⁻¹

namespace Rare

theorem lower (h : Rare q n P v) (hq : 1 ≤ (q:ℝ)) (hm : m ≤ n) :
    Rare q m P v :=
  le_trans h (by
    simpa only [one_div] using one_div_le_one_div_of_le
      (by positivity : 0 < (q:ℝ)^m) (pow_le_pow_right₀ hq hm))

theorem sum {I : Type} {D : Finset I} {f : I → X → ℂ} (hq : 1 ≤ (q:ℝ))
    (hc : D.card ≤ q) (h : ∀ i ∈ D, Rare q (n+2) P (f i)) :
    Rare q n P (∑ i ∈ D, f i) := by
  unfold Rare at *
  rw [Matrix.mulVec_sum]
  refine (weight_sum_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (Nat.cast_nonneg _)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ ≤ (q:ℝ) * (q * ((q:ℝ)^(n+2))⁻¹) := by gcongr
    _ = _ := by
      have hq' := zero_lt_one.trans_le hq
      rw [pow_add]
      field_simp

theorem sum_all {I : Type} [Fintype I] {f : I → X → ℂ} (hq : 1 ≤ (q:ℝ))
    (hc : Fintype.card I ≤ q) (h : ∀ i, Rare q (n+2) P (f i)) :
    Rare q n P (∑ i, f i) :=
  sum hq (by simpa using hc) fun i _ => h i

theorem add (h : Rare q (n+2) P v) (g : Rare q (n+2) P w) (hq : 2 ≤ (q:ℝ)) :
    Rare q n P (v+w) := by
  unfold Rare at *
  rw [Matrix.mulVec_add]
  refine (weight_add_le _ _).trans ?_
  calc
    _ ≤ (q:ℝ) * (q * ((q:ℝ)^(n+2))⁻¹) := by
      refine mul_le_mul hq ?_ (add_nonneg (weight_nonneg _) (weight_nonneg _)) (by positivity)
      exact (add_le_add h g).trans (by rw [← two_mul]; gcongr)
    _ = _ := by
      have hq' : 0 < (q:ℝ) := by linarith
      rw [pow_add]
      field_simp

theorem scale (h : Rare q n P v) {z : ℂ} (hz : ‖z‖ ≤ 1) : Rare q n P (z • v) := by
  unfold Rare at *
  rw [Matrix.mulVec_smul,weight_scale]
  exact (mul_le_of_le_one_left (weight_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans h

theorem transport (h : Rare q n P v) {A : CMatrix X}
    (hc : Q*A*P = A*P) (hp : IsStarProjection Q) {a : ℝ} (hn : 0 ≤ a) (ha : Bound a A) :
    weight ((1-Q) *ᵥ (A *ᵥ v)) ≤ a * ((q:ℝ)^n)⁻¹ := by
  have he : (1-Q)*A*(1-P) = (1-Q)*A := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,hc,
      sub_self,sub_zero]
  have h1 : Bound 1 (1-Q) := Bound.projection _ (by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,show Qᴴ = Q from hp.isSelfAdjoint])
    (by rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
      hp.isIdempotentElem.eq,sub_self,sub_zero])
  rw [Matrix.mulVec_mulVec,← he,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  refine (h1 _).trans ?_
  rw [one_mul]
  refine (ha _).trans ?_
  exact mul_le_mul_of_nonneg_left h hn

theorem carry (h : Rare q (n+2) P v) (hq : 1 ≤ (q:ℝ)) {A : CMatrix X}
    (hc : Q*A*P = A*P) (hp : IsStarProjection Q) (ha : Bound ((q:ℝ)^2) A) :
    Rare q n Q (A *ᵥ v) := by
  refine (h.transport hc hp (sq_nonneg _) ha).trans ?_
  have hq' := zero_lt_one.trans_le hq
  rw [pow_add]
  exact le_of_eq (by field_simp)

theorem parallel (h : Rare q (n+2) P v) (hq : 1 ≤ (q:ℝ)) {A : CMatrix X}
    (hc : P*A = A*P) (hp : IsStarProjection P) (ha : Bound ((q:ℝ)^2) A) :
    Rare q n P (A *ᵥ v) := by
  apply h.carry hq _ hp ha
  rw [hc,Matrix.mul_assoc,hp.isIdempotentElem.eq]

end Rare

end QuantumSwitch.Accuracy.Optimal.Precision
