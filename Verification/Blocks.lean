import Accuracy.Blocks.Theorem
import Verification.Audit

/-!
# Accuracy note, Draft 2, Section S3.1

These checks cover the initial-instrument order and both prescribed
orders. In the qubit argument the separate basis populations are
compared after the zero-decay projection.
-/

open QuantumSwitch QuantumSwitch.Accuracy QuantumSwitch.Accuracy.Blocks

example :
    ∃ b : ℝ, 0 < b ∧ ∀ (T : Register), 2 ≤ Fintype.card T →
      ∀ {M N : ℕ} {ε : ℝ} (c : SwitchCircuit T M N), Cut.Consecutive Cut.label c →
        c.Simulates ε → 0 < ε → ε ≤ 1/4 →
          b * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ ((M+N : ℕ) : ℝ) :=
  Blocks.circuit

example :
    ∃ b : ℝ, 0 < b ∧ ∀ (o : Blocks.Order) (T : Register) [Nonempty T], 2 ≤ Fintype.card T →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
        ∃ q : ℕ, cost o T ε = (q : ℕ∞) ∧
          b * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ (q : ℝ) ∧
          (q : ℝ) ≤ (Real.pi+2) * (Fintype.card T : ℝ)^2 / Real.sqrt ε :=
  Blocks.uniform

run_cmd do
  for n in [``Cut.Routes.control,``Cut.Routes.averaged,``Cut.Routes.decoupled,
    ``Cut.Routes.weight_close,``dominant,``emitted_poly,``emitted_hidden,``emitted_le,
    ``emitted_test,``measurements,``large,``decay_tp,``support,``Tested.test,``Tested.quiet,
    ``rows_probability,``pop_bound,``radial,``observed_radial,``observed_degree,
    ``power_orthogonal,``circle_square,``Degree.mean,``Degree.radial,``compare_radii,
    ``qubit,``Blocks.circuit,``ordered_seq,``programmed,``flip_switch,``exchange_simulates,
    ``both,``Blocks.upper,``Blocks.uniform] do
    Verification.checkTheorem n
