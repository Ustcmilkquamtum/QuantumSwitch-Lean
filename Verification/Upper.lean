import Paper.Upper.Complexity
import Verification.Audit

open QuantumSwitch Real

example (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : SwitchCircuit (.dim (2 ^ n))
      (2 * ⌈4 * π^2 * ((2 ^ n : ℕ) : ℝ)^2 / ε⌉₊) 1, c.Simulates ε := by
  have : Nonempty (Fin (2 ^ n)) := ⟨⟨0,by positivity⟩⟩
  obtain ⟨M,hM,c,hc⟩ := Paper.Upper.one_query (.dim (2^n)) hε
  have hd : Fintype.card (Register.dim (2^n)) = 2^n := Fintype.card_fin _
  rw [hd] at hM
  have he := Nat.add_right_cancel hM
  subst M
  exact ⟨c,hc⟩

run_cmd do
  for n in [``Yoshida.decoder_twirl, ``Yoshida.batch_map_ref, ``Yoshida.physical,
    ``Resource.fixed_dilation, ``Resource.prepared, ``DME.program_exact,
    ``DME.exact_decode, ``DME.retrieval_error, ``DME.joint_error_batch,
    ``Paper.Upper.parallel_program, ``Paper.Upper.dilation, ``Paper.Upper.parallel_switch,
    ``Paper.Upper.qubits, ``Paper.Upper.one_query, ``Paper.Upper.finite_switch,
    ``Paper.Upper.switch_bound, ``Paper.Upper.uniform] do
    Verification.checkTheorem n
