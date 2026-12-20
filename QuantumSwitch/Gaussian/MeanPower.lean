import QuantumSwitch.Gaussian.NormPower
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! # From an integrable majorant for an even moment to the first moment -/

open MeasureTheory
noncomputable section
namespace QuantumSwitch.Gaussian

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f g : X → ℝ} {p : ℕ}

theorem power_integrable (hp : 0 < p) (hf : AEStronglyMeasurable f μ)
    (hn : ∀ x, 0 ≤ f x) (hg : Integrable g μ) (h : ∀ x, f x ^ p ≤ g x) :
    Integrable f μ ∧ Integrable (fun x => f x ^ p) μ := by
  have hp' : Integrable (fun x => f x ^ p) μ :=
    hg.mono' (hf.pow p) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hn _) _)]
      exact h x)
  refine ⟨?_,hp'⟩
  refine (hp'.add (integrable_const (1:ℝ))).mono' hf (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]
  change f x ≤ f x ^ p + 1
  by_cases h₁ : 1 ≤ f x
  · exact (le_self_pow₀ h₁ hp.ne').trans (le_add_of_nonneg_right zero_le_one)
  exact (le_of_not_ge h₁).trans (le_add_of_nonneg_left (pow_nonneg (hn x) p))

theorem mean_power_le (hp : 0 < p) (hf : AEStronglyMeasurable f μ)
    (hn : ∀ x, 0 ≤ f x) (hg : Integrable g μ) (h : ∀ x, f x ^ p ≤ g x) :
    (∫ x, f x ∂μ)^p ≤ ∫ x, g x ∂μ := by
  obtain ⟨hi,hp'⟩ := power_integrable hp hf hn hg h
  exact ((convexOn_pow p).map_integral_le (continuousOn_pow p) isClosed_Ici
    (Filter.Eventually.of_forall hn) hi hp').trans (integral_mono hp' hg h)

end QuantumSwitch.Gaussian
