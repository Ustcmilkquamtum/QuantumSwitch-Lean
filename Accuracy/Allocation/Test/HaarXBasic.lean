import Accuracy.Allocation.Test.Average
import Accuracy.Cut.Haar

/-! # A unit Haar input and its orthogonal rejection test -/

open Matrix QIT MeasureTheory Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test.HaarX
open Score Physical

variable {I B H : Type} [Fintype I] [DecidableEq I] [Fintype H]
  (o : I) (U : Matrix.unitaryGroup I ℂ)

/-- A fixed column of a normalized Haar-distributed unitary. -/
def x : Ket I := Matrix.of fun i _ => U.val i o

@[simp] theorem x_apply (i : I) : x o U i () = U.val i o := rfl

theorem x_continuous : Continuous (x o) := by
  apply continuous_matrix
  intro i _
  exact continuous_subtype_val.matrix_elem i o

theorem x_iso : (x o U)ᴴ * x o U = 1 := by
  have he : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  ext ⟨⟩ ⟨⟩
  change (U.valᴴ * U.val) o o = _
  simp [he]

theorem x_mass : mass (x o U) = 1 := by
  rw [mass,Matrix.trace_mul_comm,x_iso]
  simp

theorem x_norm : ‖x o U‖ ≤ 1 :=
  (TwoSided.opNorm_le_one_iff_gram_le_one _).mpr (x_iso o U).le

theorem reject_zero : (1 - x o U * (x o U)ᴴ) * x o U = 0 := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,x_iso,Matrix.mul_one,sub_self]

theorem reject_idem :
    (1 - x o U * (x o U)ᴴ)ᴴ * (1 - x o U * (x o U)ᴴ) = 1 - x o U * (x o U)ᴴ := by
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.mul_one,
    ← Matrix.mul_assoc _ (x o U),reject_zero,Matrix.zero_mul,sub_zero]

theorem reject_norm : ‖1 - x o U * (x o U)ᴴ‖ ≤ 1 := by
  rw [TwoSided.opNorm_le_one_iff_gram_le_one,reject_idem]
  exact sub_le_self _ (posSemidef_self_mul_conjTranspose _).nonneg

def rejected (V : H → CMatrix I) (y : Ket I) : ℝ :=
  ∑ h, mass ((1 - y * yᴴ) * V h * y)

def residual (V : H → CMatrix I) : ℝ :=
  ∑ h, mass (bellScale I • (V h - ((V h).trace / (Fintype.card I:ℂ)) • (1 : CMatrix I)))

theorem projector_continuous : Continuous fun U => x o U * (x o U)ᴴ :=
  (x_continuous o).matrix_mul (x_continuous o).matrix_conjTranspose

theorem projector_integrable [Nonempty I] :
    Integrable (fun U => x o U * (x o U)ᴴ) unitaryHaarMeasure :=
  (projector_continuous o).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mean_projector [Nonempty I] :
    (∫ U, x o U * (x o U)ᴴ ∂unitaryHaarMeasure) =
      (Fintype.card I : ℂ)⁻¹ • (1 : CMatrix I) := by
  ext i j
  rw [Yoshida.entry_integral (projector_integrable o)]
  simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply, x, Matrix.of_apply,
    Complex.star_def, Cut.first_moment, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

def sandwich [Fintype B] (V : Matrix B I ℂ) : CMatrix I →ₗ[ℂ] ℂ where
  toFun M := (V * M * Vᴴ).trace
  map_add' _ _ := by rw [Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]
  map_smul' _ _ := by rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul]; rfl

omit [DecidableEq I] in
theorem image_mass [Fintype B] (V : Matrix B I ℂ) (y : Ket I) :
    mass (V * y) = (sandwich V (y*yᴴ)).re := by
  simp only [mass,sandwich,LinearMap.coe_mk,AddHom.coe_mk,Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem first [Nonempty I] [Fintype B] (V : Matrix B I ℂ) :
    (∫ U, mass (V * x o U) ∂unitaryHaarMeasure) = mass V / Fintype.card I := by
  let L := (sandwich V).toContinuousLinearMap
  have hi := L.integrable_comp (projector_integrable o)
  simp_rw [image_mass]
  change (∫ U, (L (x o U * (x o U)ᴴ)).re ∂unitaryHaarMeasure) = _
  refine (integral_re hi).trans ?_
  rw [L.integral_comp_comm (projector_integrable o),mean_projector,
    map_smul]
  change (((Fintype.card I : ℂ)⁻¹) * (V * (1 : CMatrix I) * Vᴴ).trace).re = _
  rw [Matrix.mul_one,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_inv_mul]
  rfl

end QuantumSwitch.Accuracy.Allocation.Test.HaarX
