import Accuracy.Allocation.Test.SharpPositive
import Verification.Audit

/-! # Allocation lemma, the exact one-mark probability and positive effect comparison -/

open QuantumSwitch.Accuracy.Allocation.Test

example {N : ℕ} (h : 0 < N) :
    1 / (Real.exp 1 * N) ≤ (1/(N:ℝ)) * (1-1/(N:ℝ))^(N-1) :=
  one_mark_probability h

run_cmd do
  for n in [``one_mark_weight,``one_mark_probability,``exact_one_mark,``sharp_choi,
    ``sharp_positive,``sharp_selection,``sharp_effect] do
    Verification.checkTheorem n
