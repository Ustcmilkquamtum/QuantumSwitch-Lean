import QuantumSwitch.Gaussian.Density
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Invariance of the standard law under real isometries

The coordinates use the product Lebesgue measure. An invertible real
linear change of variables scales that measure by a constant. If it
fixes the density, normalization determines the constant.
-/

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace QuantumSwitch.Gaussian

variable {I : Type} [Fintype I]

def lengthSq (x : I → ℂ) : ℝ := ∑ i, ‖x i‖^2

theorem lengthSq_norm (x : I → ℂ) :
    lengthSq x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ I)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem preserve (L : (I → ℂ) ≃ₗ[ℝ] (I → ℂ)) (hL : ∀ x, lengthSq (L x) = lengthSq x) :
    MeasurePreserving L (standard I) (standard I) := by
  have hm : Measurable L := L.toLinearMap.continuous_of_finiteDimensional.measurable
  have hd : LinearMap.det L.toLinearMap ≠ 0 :=
    by rw [← LinearEquiv.coe_det]; exact (LinearEquiv.det L).ne_zero
  let t := ENNReal.ofReal |(LinearMap.det L.toLinearMap)⁻¹|
  have he : Measure.map L (volume : Measure (I → ℂ)) = t • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  have hu (x : I → ℂ) : density (L x) = density x := by
    unfold lengthSq at hL
    rw [density,density,hL]
  have ht : Measure.map L (standard I) = t • standard I := by
    rw [standard_density,← withDensity_smul_measure,← he]
    ext s hs
    rw [Measure.map_apply hm hs,withDensity_apply _ (hm hs),withDensity_apply _ hs,
      setLIntegral_map hs density_continuous.measurable.ennreal_ofReal hm]
    simp only [hu]
  have hh := congrArg (fun μ : Measure (I → ℂ) => μ Set.univ) ht
  simp [Measure.map_apply hm] at hh
  exact ⟨hm,by rw [ht,← hh,one_smul]⟩

theorem orthogonal (U : EuclideanSpace ℂ I ≃ₗᵢ[ℝ] EuclideanSpace ℂ I) :
    MeasurePreserving (fun x : I → ℂ => (U (WithLp.toLp 2 x)).ofLp) (standard I) (standard I) := by
  let e := (WithLp.linearEquiv 2 ℝ (I → ℂ))
  let L := (e.symm.trans U.toLinearEquiv).trans e
  apply preserve L
  intro x
  rw [lengthSq_norm,lengthSq_norm]
  exact congrArg (fun a : ℝ => a^2) (U.norm_map _)

end QuantumSwitch.Gaussian
