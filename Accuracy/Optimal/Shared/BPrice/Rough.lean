import Accuracy.Optimal.Shared.BPrice.Ref
import Accuracy.Optimal.Shared.BPrice.Grid

/-! # A simultaneous row estimate without a freshness assumption -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

theorem grid_bound (f : Pair k → S.Evidence C a → ℂ) :
    grid (tab S C a e s) f ≤ (k:ℝ)^2 * ∑ p, weight (f p) := by
  rw [grid_gram (unit S C a e e s (0,0)) (by simp [unit_cross])]
  refine (weight_sum_le _ _).trans ?_
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (sq_nonneg _)
  rw [weight_form,unit_cross,ite_eq_left rfl]
  apply testReal_bound
  · simp only [tab,Setting.piece_adj,col_adj,Matrix.conjTranspose_one]
  simp only [tab,Setting.piece_mul,col_mul,Matrix.one_mul,ite_true]

theorem rough_double (v : Pair k → Pair k → S.Evidence C a → ℂ) :
    weight (∑ l, ∑ m, S.atomB C a c e s l m *ᵥ v l m) ≤
      144 * ((k:ℝ)^2 * ∑ l, ∑ m, weight (v l m)) := by
  apply (row_charge S C a c e s v).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [joint_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => grid_bound S C a e s _

theorem rough :
    RowNorm (144*k) (S.rowB C a c e s) := by
  apply RowNorm.of_sum
  intro v
  rw [refLift_sum,weight_scale,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left
    (rough_double S C a c e s (refLift S C a v)) (sq_nonneg _)).trans_eq ?_
  rw [refLift_weight]
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  field_simp

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
