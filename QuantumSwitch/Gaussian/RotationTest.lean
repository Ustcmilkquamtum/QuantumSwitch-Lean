import QuantumSwitch.Gaussian.Coefficients
import QuantumSwitch.Gaussian.Bilinear

/-! # The first input rotation is isometric, the second is a linear test -/

open Matrix Finset QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K R : Type} [Fintype K] [Fintype R]

def cascade (W V : StiefelArray K R) (v : R × R → ℂ) : Matrix K K ℂ :=
  ∑ j, opBlock V j * mix W (sectionVec v j)

theorem cascade_mv (W V : StiefelArray K R) (v : R × R → ℂ) :
    lengthSq (productMap W V *ᵥ v) = lengthSq (entries (cascade W V v)) := by
  simp only [lengthSq,Fintype.sum_prod_type,product_mv,entries,cascade,Matrix.sum_apply]
  rw [sum_comm]

theorem cascade_mul (W V : StiefelArray K R) (v : R × R → ℂ) (A : Matrix K K ℂ) :
    cascade (W*A) V v = cascade W V v * A := by
  simp only [cascade,mix_mul,Finset.sum_mul,Matrix.mul_assoc]

variable [DecidableEq K] [DecidableEq R]

theorem first_rotate (W V : StiefelArray K R) (U : Frame K) :
    ‖productMap (W*U.val) V‖^2 ≤ ‖productMap W V‖^2 := by
  apply matrix_le _ (sq_nonneg _)
  intro v hv
  rw [cascade_mv,cascade_mul,right_length _ (Matrix.mem_unitaryGroup_iff.mp U.property),
    ← cascade_mv]
  exact (lengthSq_mv _ _).trans_eq (by rw [hv,mul_one])

def testMap (W V : StiefelArray K R) : Matrix K K ℂ →L[ℂ] Bundle K R :=
  (inputRight W V).toContinuousLinearMap

omit [Fintype R] [DecidableEq K] [DecidableEq R] in
theorem testMap_apply (W V : StiefelArray K R) (A : Matrix K K ℂ) :
    testMap W V A = productMap W (V*A) := rfl

theorem cap_transfer [Nonempty K] {W V : StiefelArray K R} (L : Matrix K K ℂ) :
    cap W (V * L) ≤ ‖testMap W V‖^2 * ‖L‖^2 := by
  apply cap_le (by positivity)
  intro U
  refine (first_rotate _ _ _).trans ?_
  rw [Matrix.mul_assoc,← testMap_apply,← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) (((testMap W V).le_opNorm _).trans ?_) 2
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans_eq ?_) (norm_nonneg _)
  have hu : ‖U.2.val‖ = 1 := CStarRing.norm_of_mem_unitary U.2.property
  rw [hu,mul_one]

end QuantumSwitch.Gaussian
