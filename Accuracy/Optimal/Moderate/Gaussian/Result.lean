import Accuracy.Optimal.Moderate.Gaussian.IBP
import Accuracy.Optimal.Moderate.Gaussian.Ideal
import Accuracy.Optimal.Moderate.Gaussian.Law

/-!
# The moderate Gaussian prior

For every k at least 200, the cutoff can be chosen independently on
each of the three factors. Its normalized expectation obeys the ideal
signal estimate and both normalized integration rules.
-/

open Matrix QIT
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Prior
open Lower Lower.Frame

theorem gaussian_prior (k : ℕ) [NeZero k] (hk : 200 ≤ k) :
    ∃ p : Law k,
      (k:ℝ)^3 / 8 ≤ (p.mean fun x => ((∏ j, weight (coord x j) : ℝ) : ℂ)).re ∧
      ∀ (j : Fin 3) (m : Pair k) (F : Draw k → ℂ) (M : ℝ), ContDiff ℝ 1 F →
        (∀ x, Good x → ‖F x‖ ≤ M) →
        ‖p.mean (fun x => conj (coord x j m) * F x) -
          (k:ℂ)⁻¹ * p.mean (fun x => δ F x (j,m))‖ ≤ M * Real.exp (-(k:ℝ)) ∧
        ‖p.mean (fun x => coord x j m * F x) -
          (k:ℂ)⁻¹ * p.mean (fun x => δbar F x (j,m))‖ ≤ M * Real.exp (-(k:ℝ)) := by
  obtain ⟨p⟩ := exists_law k hk
  exact ⟨p,p.ideal hk,fun j m _ _ hf h => ⟨p.ibp j m hf h,p.ibp_bar j m hf h⟩⟩

end QuantumSwitch.Accuracy.Optimal.Moderate.Prior
