import Accuracy.TwoSidedCorrection.PortWitness
import Accuracy.TwoSidedCorrection.ProductChains
import Verification.Audit

/-! # Draft 2 S4.2–S4.4, including the full fourth moment and changing ancillary spaces -/

open QuantumSwitch.Accuracy.TwoSided
open Auxiliary Ports

example (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    {L : ℕ} (hL : threshold ≤ L) :
    ∃ n : ℕ, n+1 ≤ (2 * Fintype.card T ^ 2 - Fintype.card T) * L ∧
      ∃ p : Readout T n (L : ℝ)⁻¹ profileScale, p.Full := port_witness T hL

run_cmd do
  for n in [``function_rotate,``Chosen.explicit_readout,``Readout.second,
    ``Readout.unit_square,``Readout.size,``port_witness,
    ``ResourceMoments.chain_norm,``ResourceMoments.two_insertions,``ResourceMoments.compressed_two,
    ``ResourceMoments.compressed_long,``ResourceMoments.product_chain,``Program.fixedAmplitude_bound,
    ``port_amplitude] do
    Verification.checkTheorem n
