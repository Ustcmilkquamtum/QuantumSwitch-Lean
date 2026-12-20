import Accuracy.Lower.Encoded.KnownBudget
import Verification.Audit

/-! # Audit of the fourth-order construction for known encoded oracles -/

open QIT QuantumSwitch QuantumSwitch.Accuracy.Lower.Rare
open QuantumSwitch.Accuracy.Lower.Rare.Encoded

set_option synthInstance.maxSize 4096

example (α : ℝ) (ha : 0 < α) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (k : ℕ) [NeZero k] (P : Probability), 0 < P.p → ∀ (T : Register)
        (V : ReferenceIsometry (Code k) T) (σ : State (Code k)),
        ∃ M N : ℕ, M + N ≤ 2 * ⌈2 * (⌈α*(k:ℝ)^2⌉₊:ℝ) / P.p⌉₊ + 2 ∧
        ∃ d : SwitchCircuit T M N, ∀ A B : Channel (Fin k) (Fin k),
          CompleteBound
            (d.output (reset V σ (oracle P 0 A)) (reset V σ (oracle P 1 B)))
            (qSwitch (reset V σ (oracle P 0 A)) (reset V σ (oracle P 1 B)))
            (C * (P.p^4 + Real.exp (-c*(k:ℝ)))) := encoded_family α ha

run_cmd do
  for n in [``fromKraus_eq, ``Tap.outcome, ``exact_split, ``decoder, ``two_banks,
    ``live_programs, ``code_circuit, ``reset_switch, ``lift_circuit, ``encoded_family,
    ``known_budget] do
    Verification.checkTheorem n
