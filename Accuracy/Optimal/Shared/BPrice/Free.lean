import Accuracy.Optimal.Shared.BPrice.Fee

/-! # Leaving the second matrix-unit index free -/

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

def raw (m l : Pair k) :=
  S.piece C a false s c e (columnUnit l) (columnUnit m) 1

theorem raw_cross (x y z w i j : Fin k) :
    (raw S C a c e s (i,j) (x,y))ᴴ * raw S C a c e s (i,j) (z,w) =
      if x = z then S.piece C a false s e e (columnUnit (y,w)) (columnUnit (j,j)) 1
        else 0 := by
  simp only [raw,Setting.piece_adj,Setting.piece_mul,col_adj,col_mul,ite_true,
    Matrix.conjTranspose_one,Matrix.one_mul]
  split <;> simp [Setting.piece_zero₁]

theorem raw_sum (x y z w : Fin k) :
    (∑ m, (raw S C a c e s m (x,y))ᴴ * raw S C a c e s m (z,w)) =
      if x = z then (k:ℂ) • S.grpLine C a false s e 0 y w else 0 := by
  simp only [Fintype.sum_prod_type,raw_cross,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Setting.sumY,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Setting.grpLine,
    ite_true,Nat.cast_smul_eq_nsmul]

theorem free (v : Pair k → S.Evidence C a → ℂ) :
    (∑ m, weight ((k:ℂ)⁻¹ • ∑ l, S.atomB C a c e s l m *ᵥ v l)) ≤
      144 / k * S.atX C a s v := by
  have ht := price_diagonal (raw S C a c e s) _ (raw_sum S C a c e s) v
  simp only [Setting.atomB,marked,← Matrix.mulVec_mulVec,← Matrix.mulVec_sum,
    weight_scale,← Finset.mul_sum,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ =>
    price_bound S C a s (∑ l, raw S C a c e s m l *ᵥ v l))) (sq_nonneg _)).trans ?_
  rw [← Finset.mul_sum,ht,Setting.atX,Setting.panel_B]
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [← mul_assoc (144:ℝ),← mul_assoc,show (k:ℝ)⁻¹ ^ 2 * (144 * k) = 144/k by field_simp]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun _ _ => S.grpLine_le C a e s false 0 _)) (by positivity)

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
