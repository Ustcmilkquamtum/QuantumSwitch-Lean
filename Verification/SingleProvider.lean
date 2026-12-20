import Paper.Exact.SingleProvider
import Verification.Audit

/-! # Deterministic single-use reading of Letter Corollary 1 -/

open QuantumSwitch QuantumSwitch.Paper.Exact QIT

example (d q : ℕ) (hd : 2 ≤ d) (E : Register)
    (c : Circuit (Circuit.homPorts (Fin q) (.dim d)) (.dim d) ((Register.dim d).tensor E)
      Finset.univ) :
    ¬ ∀ A : Channel (Fin d) (Fin d), ∃ v : Dilation A E,
      c.channel (fun _ => A) = Channel.ofReferenceIsometry v.iso :=
  no_single_isometry hd c

run_cmd do
  for n in [``TwoCopies.embed, ``TwoCopies.covers, ``run_twice, ``no_single_isometry] do
    Verification.checkTheorem n
