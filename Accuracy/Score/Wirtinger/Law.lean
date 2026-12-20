import Accuracy.Score.Wirtinger.Normalization

/-!
# The normalized cutoff Gaussian as a probability measure

The law of the first coordinate in the physical experiment. The
with-density formulas are stated for genuine Bochner integrals and
include integrability of the potentially unbounded score.
-/

open Matrix QIT Filter MeasureTheory QuantumSwitch.Gaussian Set
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (u : Cutoff I) {p : ℝ}

def weight (x : Raw I) := ENNReal.ofReal (u.F (array x) / Z u)

def law : Measure (Raw I) := (standard (I × I)).withDensity (weight u)

theorem weight_measurable : Measurable (weight u) :=
  ((u.smooth.continuous.comp (reshape I).continuous).measurable.div_const _).ennreal_ofReal

theorem weight_lt : ∀ᵐ x ∂standard (I × I), weight u x < ∞ :=
  Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem weight_real (x : Raw I) : (weight u x).toReal = u.F (array x) / Z u :=
  ENNReal.toReal_ofReal (div_nonneg (u.bounds _).1 (Z_pos u).le)

instance law_probability : IsProbabilityMeasure (law u) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  change ∫⁻ x, ENNReal.ofReal (u.F (array x) / Z u) ∂standard (I × I) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (u.integrable.div_const (Z u))
    (Eventually.of_forall fun _ => div_nonneg (u.bounds _).1 (Z_pos u).le),
    integral_div]
  change ENNReal.ofReal (Z u / Z u) = 1
  rw [div_self (Z_pos u).ne', ENNReal.ofReal_one]

theorem law_support : ∀ᵐ x ∂law u, x ∈ tsupport u.g := by
  rw [law, ae_withDensity_iff (weight_measurable u)]
  filter_upwards with x hx
  by_contra ho
  have hz : u.F (array x) = 0 :=
    Complex.ofReal_eq_zero.mp (notMem_tsupport_iff_eventuallyEq.mp ho).eq_of_nhds
  exact hx (by simp [weight, hz])

theorem law_integral (f : Raw I → ℂ) :
    (∫ x, f x ∂law u) = (∫ x, u.g x * f x ∂standard (I × I)) / (Z u : ℂ) := by
  rw [law, integral_withDensity_eq_integral_toReal_smul (weight_measurable u) (weight_lt u),
    ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [weight_real, Complex.real_smul, Complex.ofReal_div, Cutoff.g]
  ring

theorem S_law (hp : 0 < p) : Integrable (S u p) (law u) := by
  rw [law, integrable_withDensity_iff_integrable_smul₀'
    (weight_measurable u).aemeasurable (weight_lt u)]
  have he : (fun x => (weight u x).toReal • S u p x) =
      (fun x => (Z u)⁻¹ • weighted u p x) := by
    funext x
    rw [weight_real, ← S_weighted, Cutoff.g, real_smul, smul_smul, div_eq_inv_mul]
  rw [he]
  exact (weighted_integrable u hp).smul (Z u)⁻¹

theorem S_law_norm (hp : 0 < p) : (∫ x, ‖S u p x‖ ∂law u) ≤ 4096 / p := by
  rw [law, integral_withDensity_eq_integral_toReal_smul (weight_measurable u) (weight_lt u)]
  refine le_trans (le_of_eq ?_) (S_mean u hp)
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [weight_real, smul_eq_mul]
  ring

end QuantumSwitch.Accuracy.Score.Wirtinger
