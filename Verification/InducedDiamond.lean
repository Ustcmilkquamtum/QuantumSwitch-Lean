import QuantumSwitch.Channels.Induced.Diamond
import Verification.Audit

/-! # The operational metric is the half-diamond norm -/

open QIT QuantumSwitch

example {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (Φ Ψ : Channel X Y) (ε : ℝ) :
    CompleteBound Φ Ψ ε ↔
      (1/2:ℝ) * sSup {z : ℝ | ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R)
        (M : CMatrix (X × R)), traceNorm M ≤ 1 ∧
          traceNorm (MatrixMap.kron (Φ.map - Ψ.map) (Channel.idChannel R).map M) = z} ≤ ε :=
  CompleteBound.iff_half_induced

example {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Φ Ψ : Channel X Y) (ε : ℝ) :
    CompleteBound Φ Ψ ε ↔
      ∀ (R : Type) [Fintype R] [DecidableEq R] (M : CMatrix (X × R)),
        traceNorm (MatrixMap.kron (Φ.map - Ψ.map) (Channel.idChannel R).map M) ≤
          2 * ε * traceNorm M :=
  CompleteBound.iff_all_matrices

run_cmd do
  for n in [``Induced.on_positive,``Induced.on_hermitian,``Induced.amplified_states,
    ``Induced.tagged_hermitian,``Induced.tagged_norm,``Induced.tagged_map,
    ``Induced.on_matrix,``Induced.actions_zero,``Induced.actions_bounded,``Induced.actions_le,
    ``Induced.state_le_actions,``Wires.recover_reference,``CompleteBound.iff_diamond,
    ``CompleteBound.iff_all_matrices,``diamondDistance_eq_half_induced,
    ``CompleteBound.iff_half_induced] do
    Verification.checkTheorem n
