import Accuracy.Allocation.Test.HaarXMoments

/-! # The part accepted by the input-output overlap test -/

open Matrix QIT MeasureTheory Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test.HaarX
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (o : I) (V : CMatrix I)

def against (V : CMatrix I) : CMatrix I →ₗ[ℂ] ℂ where
  toFun M := (M * Vᴴ).trace
  map_add' _ _ := by rw [Matrix.add_mul,Matrix.trace_add]
  map_smul' _ _ := by rw [Matrix.smul_mul,Matrix.trace_smul]; rfl

def accepted (V : CMatrix I) (y : Ket I) : ℝ :=
  (against V ((y*yᴴ) * V * (y*yᴴ))).re

omit [Nonempty I] in
theorem split_test (U : Matrix.unitaryGroup I ℂ) :
    mass ((1 - x o U * (x o U)ᴴ) * V * x o U) =
      mass (V * x o U) - accepted V (x o U) := by
  let P := x o U * (x o U)ᴴ
  let G := V * x o U
  have h : (1-P)ᴴ * (1-P) = 1-P := reject_idem o U
  rw [Matrix.mul_assoc]
  change mass ((1-P)*G) = _
  rw [mass,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.mul_assoc,Matrix.sub_mul,
    Matrix.one_mul,Matrix.trace_sub,Complex.sub_re]
  simp only [P,G,accepted,against,LinearMap.coe_mk,AddHom.coe_mk,mass,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]

omit [Nonempty I] in
theorem against_trace :
    (against V (V + V.trace • (1 : CMatrix I))).re = mass V + ‖V.trace‖^2 := by
  rw [map_add,map_smul,smul_eq_mul]
  change (V * Vᴴ).trace.re + (V.trace * ((1 : CMatrix I) * Vᴴ).trace).re = _
  rw [Matrix.one_mul,Matrix.trace_conjTranspose,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rfl

theorem accepted_mean :
    (∫ U, accepted V (x o U) ∂unitaryHaarMeasure) =
      (mass V + ‖V.trace‖^2) / ((Fintype.card I:ℝ) * (Fintype.card I + 1)) := by
  let L := (against V).toContinuousLinearMap
  let f := fun U => (x o U * (x o U)ᴴ) * V * (x o U * (x o U)ᴴ)
  have hi : Integrable f unitaryHaarMeasure := two_integrable o V
  have he : (Fintype.card I:ℝ) * (Fintype.card I + 1) *
      (L (∫ U, f U ∂unitaryHaarMeasure)).re = mass V + ‖V.trace‖^2 := by
    rw [← against_trace V,← mean_two o V,map_smul,smul_eq_mul]
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
      ← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  rw [eq_div_iff (by positivity : (Fintype.card I:ℝ) * (Fintype.card I + 1) ≠ 0),mul_comm]
  rw [← L.integral_comp_comm hi] at he
  exact (congrArg ((Fintype.card I:ℝ) * (Fintype.card I + 1) * ·)
    (integral_re (L.integrable_comp hi))).trans he

theorem first_integrable {B : Type} [Fintype B] (A : Matrix B I ℂ) :
    Integrable (fun U => mass (A * x o U)) unitaryHaarMeasure := by
  simp_rw [image_mass]
  exact ((sandwich A).toContinuousLinearMap.integrable_comp (projector_integrable o)).re

theorem accepted_integrable : Integrable (fun U => accepted V (x o U)) unitaryHaarMeasure :=
  ((against V).toContinuousLinearMap.integrable_comp (two_integrable o V)).re

theorem reject_integrable : Integrable
    (fun U => mass ((1 - x o U * (x o U)ᴴ) * V * x o U)) unitaryHaarMeasure := by
  simp_rw [split_test]
  exact (first_integrable o V).sub (accepted_integrable o V)

theorem rejected_mean_one :
    (∫ U, mass ((1 - x o U * (x o U)ᴴ) * V * x o U) ∂unitaryHaarMeasure) =
      mass V / Fintype.card I -
        (mass V + ‖V.trace‖^2) / ((Fintype.card I:ℝ) * (Fintype.card I + 1)) := by
  simp_rw [split_test]
  rw [integral_sub (first_integrable o V) (accepted_integrable o V),first,accepted_mean]

end QuantumSwitch.Accuracy.Allocation.Test.HaarX
