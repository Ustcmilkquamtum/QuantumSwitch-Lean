import QuantumSwitch.Gaussian.Products
import QuantumSwitch.Gaussian.Convex
import QuantumSwitch.Gaussian.RadialLoss

/-! # Averaging the two independent positive factors in a Kraus product -/

open Matrix Finset MeasureTheory QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K R : Type} [Fintype K] [Fintype R]

omit [Fintype R] in
theorem product_smul (W V : StiefelArray K R) (z w : ℂ) :
    productMap (z • W) (w • V) = (w*z) • productMap W V := by
  ext p q
  simp only [productMap,opBlock,Matrix.of_apply,Matrix.mul_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable [DecidableEq K]

def inputLeft (W V : StiefelArray K R) : Matrix K K ℂ →ₗ[ℂ] Bundle K R where
  toFun X := productMap (W * X) V
  map_add' X Y := by
    rw [Matrix.mul_add]
    ext p q
    simp [productMap,opBlock,Matrix.mul_apply,mul_add,sum_add_distrib]
  map_smul' c X := by
    rw [Matrix.mul_smul]
    simpa using product_smul (W * X) V c 1

def inputRight (W V : StiefelArray K R) : Matrix K K ℂ →ₗ[ℂ] Bundle K R where
  toFun Y := productMap W (V * Y)
  map_add' X Y := by
    rw [Matrix.mul_add]
    ext p q
    simp [productMap,opBlock,Matrix.mul_apply,add_mul,sum_add_distrib]
  map_smul' c X := by
    rw [Matrix.mul_smul]
    simpa using product_smul W (V * X) 1 c

variable [DecidableEq R]

theorem mean_inputLeft (W V : StiefelArray K R) :
    (∫ x, productMap (W * radiusMat x) V ∂standard ((K × R) × K)) =
      productMap (W * meanRadius (K × R) K) V :=
  (inputLeft W V).toContinuousLinearMap.integral_comp_comm (radius_integrable (K × R) K)

theorem mean_inputRight (W V : StiefelArray K R) :
    (∫ x, productMap W (V * radiusMat x) ∂standard ((K × R) × K)) =
      productMap W (V * meanRadius (K × R) K) :=
  (inputRight W V).toContinuousLinearMap.integral_comp_comm (radius_integrable (K × R) K)

def weighted (W V : StiefelArray K R) (z : Draw K R × Draw K R) :=
  productMap (W * radiusMat z.1) (V * radiusMat z.2)

set_option maxHeartbeats 600000 in
omit [DecidableEq R] in
theorem weighted_continuous (W V : StiefelArray K R) : Continuous (weighted W V) :=
  (productMap_continuous (K := K) (R := R)).comp (Continuous.prodMk
    (continuous_const.matrix_mul (radiusMat_continuous.comp continuous_fst))
    (continuous_const.matrix_mul (radiusMat_continuous.comp continuous_snd)))

theorem weighted_integral (W V : StiefelArray K R)
    (hf : Integrable (weighted W V) (doubles ((K × R) × K))) :
    (∫ z, weighted W V z ∂doubles ((K × R) × K)) =
      productMap (W * meanRadius (K × R) K) (V * meanRadius (K × R) K) := by
  unfold doubles at hf ⊢
  rw [integral_prod _ hf]
  simp only [weighted,mean_inputRight,mean_inputLeft]

theorem weighted_sq (W V : StiefelArray K R)
    (hi : Integrable (fun z => ‖weighted W V z‖^2) (doubles ((K × R) × K))) {t : ℝ}
    (h : meanRadius (K × R) K = (t : ℂ) • (1 : Matrix K K ℂ)) :
    t^4 * ‖productMap W V‖^2 ≤ (∫ z, ‖weighted W V z‖^2 ∂doubles ((K × R) × K)) := by
  have hm := (weighted_continuous W V).aestronglyMeasurable (μ := doubles ((K × R) × K))
  refine le_trans (le_of_eq ?_) (square_mean_le hm hi)
  rw [weighted_integral W V (integrable_of_square hm hi),h,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.mul_one,product_smul,norm_smul,norm_mul,mul_pow,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

end QuantumSwitch.Gaussian
