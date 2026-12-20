import Accuracy.OneQuery
import Accuracy.Cut.OneControl
import Verification.Audit

/-!
# Accuracy note, Draft 2, Section S2.2

A single occurrence of one channel may appear at an adaptive time.
The lower bound charges only the other channel. The upper bound on
the attained optimum includes both channels.
-/

open QuantumSwitch QuantumSwitch.Accuracy QuantumSwitch.Accuracy.Cut

example :
    ∃ b : ℝ, 0 < b ∧ ∀ T : Register, 2 ≤ Fintype.card T →
      ∀ {M : ℕ} {ε : ℝ} (c : SwitchCircuit T M 1), c.Simulates ε →
        0 < ε → ε ≤ 1/4 → b * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ (M : ℝ) :=
  OneQuery.circuit

example :
    ∃ b : ℝ, 0 < b ∧ ∀ (T : Register) [Nonempty T], 2 ≤ Fintype.card T →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
        ∃ m n : ℕ, Qone T ε = ((m+1 : ℕ) : ℕ∞) ∧ D T ε = (n : ℕ∞) ∧
          b * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ (m : ℝ) ∧
          b * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ (n : ℝ) ∧
          (m : ℝ) + 1 ≤ (Real.pi+2) * (Fintype.card T : ℝ)^2 / Real.sqrt ε ∧
          (n : ℝ) ≤ (Real.pi+2) * (Fintype.card T : ℝ)^2 / Real.sqrt ε :=
  OneQuery.uniform

run_cmd do
  for n in [``exists_cuts,``Prefix.count,``Path.homogeneous,``exists_routes,
    ``exposed_polynomial,``exposed_hidden,``control_transfer,``Routes.transfer,
    ``Routes.identity_control,``Routes.decoupled,``UsesOnce.effect,``Routes.one_effect,
    ``Close.product,``bell_integral,``Close.normalized,``Close.gap_test,
    ``Routes.one_bell,``Routes.one_bell_error,``Routes.one_bell_decoupled,
    ``Routes.front_tests,``one_cut,``one_large,``mixed_product,``Cut.fixed,
    ``OneQuery.circuit,``OneQuery.uniform] do
    Verification.checkTheorem n
