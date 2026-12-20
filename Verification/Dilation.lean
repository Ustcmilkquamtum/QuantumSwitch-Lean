import Paper.Exact.Dilation
import QuantumSwitch.QueryComplexity.Dilation
import QuantumSwitch.QueryComplexity.Program
import Verification.Audit

open QuantumSwitch

/- The provider is excluded even if the law is chosen separately for each channel. -/
example (d q : ℕ) (hd : 2 ≤ d) (E : Register) (μ : LawFamily (.dim d) E) :
    ¬ ∃ c : DilationCircuit (.dim d) E q, DilationCircuit.Simulates c μ 0 :=
  fun ⟨c,h⟩ => Paper.Exact.no_exact_dilation hd E μ c h

example (T : Register) [Nonempty T] (ε : ℝ) :
    QuantumSwitch.Q T ε ≤ Qone T ε ∧ Qone T ε ≤ D T ε + 1 :=
  exchange_bound T ε

run_cmd do
  for n in [``ABA.factor_with_reference, ``ABA.circuit_exact_with_reference, ``ABA.circuit_crossed,
    ``DilationLaw.haar_independent, ``DilationLaw.haar_average, ``ABA.postprocess_average,
    ``ABA.transfer, ``Provider.interact_congr, ``DilationCircuit.toSwitch_output,
    ``Qone_le_costFor_add_one, ``exchange_bound, ``Paper.Exact.Q_zero,
    ``Paper.Exact.no_exact_dilation, ``Paper.Exact.costFor_zero, ``Circuit.batch,
    ``Provider.early_joint, ``DilationCircuit.of_program] do
    Verification.checkTheorem n
