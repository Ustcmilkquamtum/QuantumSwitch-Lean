import Accuracy.Optimal.Shared.Defect.Bill
import Accuracy.Optimal.Shared.BPrice.Split

/-! # The coincident bright-minus-dark row costs one incoming X Bell test -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Defect
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open BPrice

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))
  (F : Frames k K) (n : (S.staged C a).tapes.mid s) (b : Bit)
variable (v : Pair k → S.Evidence C a → ℂ)

theorem defect_sum :
    (∑ l, S.defect C a F c e s l *ᵥ v l) =
      (∑ l, S.deltaU C a F c e s l *ᵥ v l) -
      (k:ℂ)⁻¹ • (∑ l, ∑ m, S.atomB C a c e s l m *ᵥ block S C a c e s F v l m) := by
  simp only [Setting.defect,Setting.atomB,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.sum_mulVec,Finset.sum_sub_distrib,← Finset.smul_sum,block,Matrix.mulVec_mulVec]

theorem defect_bound :
    weight (∑ l, S.defect C a F c e s l *ᵥ v l) ≤
      49 * testPair (S.portX C a F e s) v := by
  rw [defect_sum,sub_eq_add_neg]
  apply (weight_add_le _ _).trans
  have hn {X : Type} [Fintype X] (u : X → ℂ) : weight (-u) = weight u := by
    simp [weight]
  rw [hn,bright_weight,weight_scale,norm_inv,Complex.norm_natCast]
  have hu := mul_le_mul_of_nonneg_left (dark_weight S C a c e s F v) (sq_nonneg (k:ℝ)⁻¹)
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  field_simp
  ring

theorem defect_past (hv : ∀ l, (S.law C a F).filtration.Past (atB s) (v l)) :
    weight ((k:ℂ)⁻¹ • ∑ l, S.defect C a F c e s l *ᵥ v l) ≤
      588 / (k:ℝ)^2 * S.atX C a s v := by
  have hi : testPair (S.portX C a F e s) v ≤ 12 * S.atX C a s v := by
    unfold Setting.atX testPair
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => incoming S C a e s F _ (fun y => hv (x,y))
  rw [weight_scale,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (defect_bound S C a c e s F v) (sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi
    (by norm_num : (0:ℝ) ≤ 49)) (sq_nonneg _)).trans_eq
  rw [div_eq_mul_inv,inv_pow]
  ring

end QuantumSwitch.Accuracy.Optimal.Shared.Defect
