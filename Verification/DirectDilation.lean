import Accuracy.Erasure.Direct.Theorem
import Verification.Audit

/-! # A.S2.1, the common-draw experiment and the first-return lower bound -/

open Matrix QIT QuantumSwitch
open QuantumSwitch.Accuracy.Cut QuantumSwitch.Accuracy.Score
open QuantumSwitch.Accuracy.Erasure QuantumSwitch.Accuracy.Erasure.Direct
open scoped MatrixOrder ComplexOrder Kronecker

example {T E : Register} {q : ℕ} {μ : LawFamily T E} {ε : ℝ}
    {c : DilationCircuit T E q} (h : c.Simulates μ ε) (hd : 3 ≤ Fintype.card T)
    (hε : 0 < ε) (he : ε ≤ threshold 8) :
    rate 8 * ((Fintype.card T - 1 : ℕ) : ℝ)^2 / Real.sqrt ε ≤ (q : ℝ) :=
  provider h hd hε he

example :
    ∃ a ε₀ : ℝ, 0 < a ∧ 0 < ε₀ ∧ ∀ (T : Register) [Nonempty T], 3 ≤ Fintype.card T →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (⌈a * ((Fintype.card T - 1 : ℕ) : ℝ)^2 / Real.sqrt ε⌉₊ : ℕ∞) ≤ D T ε :=
  dilation

run_cmd do
  for n in [``Direct.use_handoff, ``Direct.use_call, ``Direct.use_branch, ``Direct.stages, ``Direct.gram, ``Direct.reset_run,
      ``Direct.reset_ideal, ``Direct.homogeneous, ``Direct.code_basis, ``Direct.split_hidden, ``Direct.split_trace, ``Direct.degree,
      ``Direct.polynomial, ``Direct.actual, ``Direct.weight, ``Direct.count, ``Direct.test_bound, ``Direct.tag_mass,
      ``Direct.good_negative, ``Direct.timing_probability, ``Direct.paired_map, ``Direct.timing_ideal,
      ``Direct.arm_mass, ``Direct.arm_probability, ``Direct.arm_hidden, ``Direct.send_hidden, ``Direct.hold_hidden,
      ``Direct.private_bound, ``Direct.good_lift, ``Direct.trace_lift, ``Direct.public_ideal, ``Direct.suffix_trace,
      ``Direct.public_resume, ``Direct.private_records, ``Direct.public_records, ``Direct.three_tests, ``Direct.waiting,
      ``Direct.provider, ``Direct.cost, ``Direct.dilation] do
    Verification.checkTheorem n
