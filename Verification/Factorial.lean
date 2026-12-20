import Accuracy.Allocation.Factorial.Result
import Verification.Audit

/-! # Accuracy note S3.2, specified erasures and factorial moments -/

open Matrix QIT Finset QuantumSwitch
open QuantumSwitch.Accuracy.Allocation
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T : Register} {M N : ℕ}
    (C : Layout I T) (c : SwitchCircuit T M N) (Z : CMatrix (Pair I))
    (D : Fin N → MatrixMap T T) (ρ : CMatrix T.controlled) {p : ℝ}

example (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2)
    (hd : ∀ j, (D j).IsCompletelyPositive) (ht : ∀ j, (D j).IsTracePreserving)
    (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) (S : Finset (Fin M)) :
    ∑ U ∈ Sᶜ.powerset, Factorial.probability C c Z D ρ p (S ∪ U) ≤ p^S.card :=
  Factorial.supersets_probability C c Z D ρ S hp hp' hz hd ht hρ h₁

example (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2)
    (hd : ∀ j, (D j).IsCompletelyPositive) (ht : ∀ j, (D j).IsTracePreserving)
    (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) (l : ℕ) :
    ∑ S : Finset (Fin M), (S.card.choose l:ℝ) * Factorial.probability C c Z D ρ p S ≤
      (M.choose l:ℝ) * p^l :=
  Factorial.erasure_factorial C c Z D ρ hp hp' hz hd ht hρ h₁ l

open QuantumSwitch.Accuracy.Allocation.Factorial in
run_cmd do
  for n in [``coefficient,``factorial_bound,``square_bound,``Separate.expand,
    ``evalA_separate,``forced_expansion,``forced_cp,``forced_scaled,``full_domination,
    ``full_tp,``specified,``forced_as_sum,``supersets_probability,``probability_nonneg,
    ``Factorial.normalized,``generating_function,``erasure_factorial,``erasure_square,
    ``marked_le,``marked_series,``history_series,``history_factorial,``history_square,
    ``opened_moment,``inserted_moment,``replacement_moment,``properties,``Factorial.physical] do
    Verification.checkTheorem n
