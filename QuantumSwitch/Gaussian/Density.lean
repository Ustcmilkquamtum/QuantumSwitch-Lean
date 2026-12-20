import QuantumSwitch.Gaussian.Basic

/-! # Joint Lebesgue density of the independent circular entries -/

open MeasureTheory Real Finset
open scoped ENNReal
noncomputable section
namespace QuantumSwitch.Gaussian

variable {I : Type} [Fintype I]

def density (x : I → ℂ) : ℝ := (π⁻¹)^(Fintype.card I) * exp (-(∑ i, ‖x i‖^2))

theorem density_pos (x : I → ℂ) : 0 < density x := by
  unfold density
  positivity

theorem density_continuous : Continuous (density (I := I)) := by
  unfold density
  fun_prop

theorem density_factor (x : I → ℂ) : density x = ∏ i, pdf (x i) := by
  simp only [pdf,prod_mul_distrib,prod_const,card_univ,← Real.exp_sum,sum_neg_distrib,density]

theorem density_mass : ∫ x : I → ℂ, density x = 1 := by
  simp_rw [density_factor]
  rw [integral_fintype_prod_volume_eq_pow pdf,pdf_mass,one_pow]

theorem density_integrable : Integrable (density (I := I)) := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans density_mass)

theorem standard_density (I : Type) [Fintype I] :
    standard I = volume.withDensity (fun x => ENNReal.ofReal (density x)) := by
  refine Measure.pi_eq fun s _ => ?_
  rw [withDensity_apply',
    ← ofReal_integral_eq_lintegral_ofReal density_integrable.integrableOn
      (Filter.Eventually.of_forall fun x => (density_pos x).le)]
  change ENNReal.ofReal (∫ x, density x ∂(Measure.pi (fun _ : I => (volume : Measure ℂ))).restrict
    (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  simp_rw [density_factor,one_apply]
  rw [integral_fintype_prod_eq_prod (fun _ => pdf),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (fun z => (pdf_pos z).le))]

theorem standard_integral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (I → ℂ) → V) :
    (∫ x, f x ∂standard I) = ∫ x, density x • f x := by
  rw [standard_density,integral_withDensity_eq_integral_toReal_smul
    density_continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos _).le]

theorem factor_integral {R : Type} [RCLike R] (f : I → ℂ → R) :
    (∫ x, ∏ i, f i (x i) ∂standard I) = ∏ i, ∫ z, f i z ∂standardOne :=
  integral_fintype_prod_eq_prod (μ := fun _ => standardOne) f

end QuantumSwitch.Gaussian
