import Accuracy.Upper.Ports
import Verification.Audit

open QuantumSwitch Real

example (T : Register) [Nonempty T] (hd : 2 ≤ Fintype.card T)
    (ε : ℝ) (hε : 0 < ε) :
    let N := (1 + Fintype.card T * (Fintype.card T + 1) / 2 * ⌈π / √ε⌉₊ : ℕ)
    D T ε ≤ N ∧ Qone T ε ≤ N := by
  dsimp
  rw [Nat.add_comm 1]
  exact Accuracy.Upper.port_bound hd hε

run_cmd do
  for n in [``Young.Bell.lastPort_ratio,``Port.accurate_central,``Port.fidelity_last,
    ``Port.Sine.profile_exists,``Port.compressed_coeff,``Port.fidelity_coeff,
    ``Port.accurate_exists,``Port.d_program,``Port.q_program,``ProgrammedSwitch.processor_exact,
    ``ProgrammedSwitch.physical,``Stored.physical,``Stored.of_program,``DilationCircuit.of_live,
    ``Accuracy.Upper.port_bound,``Accuracy.Upper.uniform] do
    Verification.checkTheorem n
