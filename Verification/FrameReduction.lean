import Accuracy.Lower.Frame.GaussianLaw
import Verification.Audit

/-!
# Frame reduction in Draft 2, S5.2

This audit isolates the new argument from the fixed-error theorem it
invokes. The unconditional test is at the point where that theorem is applied.
-/

open QuantumSwitch
open QuantumSwitch.Accuracy.Lower.Frame

example (fixed : FixedQuarter) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1/4 →
      ∀ {M N : ℕ} (C : SwitchCircuit (.dim d) M N), C.Simulates ε →
        c * max ((d : ℝ)^2) ((d : ℝ)^(4/3 : ℝ) * ε^(-1/3 : ℝ)) ≤
          ((M+N : ℕ) : ℝ) := power_of_fixed fixed

run_cmd do
  for n in [``Gaussian.survival, ``Gaussian.op_tail, ``Gaussian.adjoint_tail,
      ``Gaussian.wir_ibp, ``good_tail, ``projection_divergence, ``Cutoff.ibp,
      ``Cutoff.cost_bound, ``gaussian_samples, ``protocol_lower, ``response_cubic,
      ``cubic_of_fixed, ``power_of_fixed] do
    Verification.checkTheorem n
