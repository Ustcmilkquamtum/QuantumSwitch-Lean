import QuantumSwitch.Gaussian.BlockWords
import QIT.Util.Matrix.KroneckerNorm

/-! # Right multiplication of a matrix of blocks -/

open QIT Matrix QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Gaussian

variable {L K R : Type} [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]
    [Fintype R] (A : R → Matrix L L ℂ)

omit [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] in
theorem pack_continuous : Continuous (fun W : StiefelArray K R => pack A (opBlock W)) := by
  apply continuous_matrix
  intro i j
  simp only [pack,Matrix.sum_apply,Matrix.kroneckerMap_apply,opBlock,Matrix.of_apply]
  exact continuous_finsetSum _ fun t _ => continuous_const.mul (continuous_id.matrix_elem _ _)

omit [DecidableEq K] in
theorem pack_right (W : StiefelArray K R) (B : Matrix K K ℂ) :
    pack A (opBlock (W * B)) =
      pack A (opBlock W) * ((1 : Matrix L L ℂ) ⊗ₖ B) := by
  simp only [pack,Finset.sum_mul,← mul_kronecker_mul,Matrix.mul_one]
  rfl

theorem pack_bound [Nonempty K] [Nonempty R] [Nonempty L]
    (W : StiefelArray K R) (B : Matrix K K ℂ)
    (hw : ‖pack A (opBlock W)‖^2 ≤ 16384 * Fintype.card K * Fintype.card R)
    (hb : ‖B‖^2 ≤ 4 / Fintype.card (K × R)) :
    ‖pack A (opBlock (W * B))‖^2 ≤ 65536 := by
  rw [pack_right]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) 2).trans ?_
  have he := matrix_l2_opNorm_kronecker (1 : Matrix L L ℂ) B
  simp only [Matrix.kronecker,norm_one,one_mul] at he
  rw [he,mul_pow]
  refine (mul_le_mul hw hb (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [Fintype.card_prod,Nat.cast_mul]
  have hk : 0 < (Fintype.card K:ℝ) := by positivity
  have hr : 0 < (Fintype.card R:ℝ) := by positivity
  field_simp
  ring

end QuantumSwitch.Gaussian
