import Accuracy.Score.Wirtinger.Average
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Left unitary orbits of K

The lifted directions are equivariant. We package their trace pairing
as a real continuous linear map on Fréchet derivatives to apply it under
the compact group integral.
-/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] {K : CMatrix I}
abbrev Orbit (I : Type) [Fintype I] [DecidableEq I] := Matrix.unitaryGroup I ℂ

def act (U : Orbit I) : CMatrix I →L[ℝ] CMatrix I := ContinuousLinearMap.mul ℝ _ U.valᵀ

@[simp] theorem act_apply (U : Orbit I) (K : CMatrix I) : act U K = U.valᵀ * K := rfl

theorem act_continuous (I : Type) [Fintype I] [DecidableEq I] :
    Continuous (act (I := I)) := by
  have ht : Continuous (fun U : Orbit I => U.valᵀ) :=
    ((Matrix.transposeLinearEquiv I I ℂ ℂ).toContinuousLinearEquiv.continuous).comp
      continuous_subtype_val
  exact (ContinuousLinearMap.mul ℝ (CMatrix I)).continuous.comp ht

theorem act_cancel (U : Orbit I) (K H : CMatrix I) :
    (act U K)ᴴ * act U H = Kᴴ * H := by
  have hh : (U.valᵀ)ᴴ * U.valᵀ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul,
      show U.val * U.valᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.property, transpose_one]
  rw [act_apply, act_apply, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U.valᵀ,
    hh, Matrix.one_mul]

theorem gram_act (U : Orbit I) (K : CMatrix I) : gram (act U K) = gram K := act_cancel U K K

theorem gram_unit (hK : IsUnit (gram K)) : IsUnit K := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp hK
  rw [gram, Matrix.det_mul] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right h)

theorem act_unit (hk : IsUnit K) (U : Orbit I) : IsUnit (act U K) := by
  apply gram_unit
  rw [gram_act]
  exact hk.star.mul hk

theorem lift_act (hk : IsUnit K) (U : Orbit I) (H : CMatrix I) :
    lift (act U K) H = act U (lift K H) := by
  apply (show IsUnit (act U K)ᴴ from (act_unit hk U).star).mul_right_inj.mp
  rw [lift_id (act_unit hk U), act_cancel, lift_id hk]

abbrev Jac (I : Type) [Fintype I] [DecidableEq I] := CMatrix I →L[ℝ] CMatrix I

def pairing (K : CMatrix I) : Jac I →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun A := (∑ i, ∑ j, complexPart A (lift K (center (elementary i j))) j i) /
      Fintype.card I
    map_add' A B := by
      simp only [complexPart, LinearMap.coe_mk, AddHom.coe_mk, _root_.add_apply,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    map_smul' r A := by
      simp only [complexPart, LinearMap.coe_mk, AddHom.coe_mk, _root_.smul_apply,
        Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply]
      rw [← mul_div_assoc]
      simp only [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }

theorem pairing_eq (f : CMatrix I → CMatrix I) (K : CMatrix I) :
    pairing K (fderiv ℝ f K) = J f K := by
  rw [J_entry]
  rfl

def jac (f : CMatrix I → CMatrix I) (K : CMatrix I) (U : Orbit I) :=
  (fderiv ℝ f (act U K)).comp (act U)

theorem pairing_jac (f : CMatrix I → CMatrix I) (hk : IsUnit K) (U : Orbit I) :
    pairing K (jac f K U) = J f (act U K) := by
  rw [J_entry]
  change (∑ i, ∑ j, complexPart (jac f K U) (lift K (center (elementary i j))) j i) /
    Fintype.card I = _
  simp only [lift_act hk]
  simp only [D, jac, complexPart, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.comp_apply, act_apply, Matrix.mul_smul]

end QuantumSwitch.Accuracy.Score.Wirtinger
