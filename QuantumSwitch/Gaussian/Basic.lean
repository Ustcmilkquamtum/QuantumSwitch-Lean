import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Circular complex Gaussians, normalized to unit second moment

For a standard entry the real and imaginary variances are both 1/2.
The product formulation keeps index permutations measurable without
choosing a matrix norm convention.
-/

open MeasureTheory Real Finset
open scoped ENNReal
noncomputable section
namespace QuantumSwitch.Gaussian

def pdf (z : ℂ) : ℝ := π⁻¹ * exp (-‖z‖^2)

def standardOne : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal (pdf z)

theorem pdf_pos (z : ℂ) : 0 < pdf z := by unfold pdf; positivity

theorem pdf_continuous : Continuous pdf := by unfold pdf; fun_prop

theorem radial {b : ℝ} (hb : 0 < b) :
    (∫ z : ℂ, exp (-b * ‖z‖^2)) = π * b⁻¹ := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (-2 : ℝ) < 0) hb
  norm_num [Real.rpow_neg_one,Real.Gamma_one] at h
  simpa [mul_div_cancel_left₀] using h

theorem pdf_mass : ∫ z : ℂ, pdf z = 1 := by
  have h := radial (show (0 : ℝ) < 1 by norm_num)
  simp only [neg_one_mul,inv_one,mul_one] at h
  unfold pdf
  rw [integral_const_mul,h,inv_mul_cancel₀ Real.pi_pos.ne']

theorem pdf_integrable : Integrable pdf := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans pdf_mass)

theorem one_apply (s : Set ℂ) : standardOne s = ENNReal.ofReal (∫ z in s, pdf z) := by
  rw [standardOne,withDensity_apply',
    ofReal_integral_eq_lintegral_ofReal pdf_integrable.integrableOn
      (Filter.Eventually.of_forall fun z => (pdf_pos z).le)]

instance : IsProbabilityMeasure standardOne := by
  constructor
  rw [one_apply,setIntegral_univ,pdf_mass,ENNReal.ofReal_one]

theorem one_integral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℂ → V) :
    ∫ z, f z ∂standardOne = ∫ z, pdf z • f z := by
  rw [standardOne,integral_withDensity_eq_integral_toReal_smul
    pdf_continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pdf_pos _).le]

def standard (I : Type) [Fintype I] : Measure (I → ℂ) :=
  Measure.pi (fun _ => standardOne)

variable {I J : Type} [Fintype I] [Fintype J]

instance : IsProbabilityMeasure (standard I) := by unfold standard; infer_instance

theorem reindex (e : I ≃ J) :
    MeasurePreserving (fun v : I → ℂ => v ∘ e.symm) (standard I) (standard J) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : J => ℂ)
    (fun _ => standardOne) e
  unfold standard
  convert h using 1
  funext v j
  obtain ⟨i,rfl⟩ := e.surjective j
  simp [MeasurableEquiv.coe_piCongrLeft]

end QuantumSwitch.Gaussian
