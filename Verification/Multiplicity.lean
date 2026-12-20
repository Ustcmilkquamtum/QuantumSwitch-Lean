import QuantumSwitch.Young.HookContent
import Verification.Audit

open QuantumSwitch Young QIT Matrix
open scoped Kronecker

variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    {μ ν : YoungDiagram}

example (hμ : μ.card = n) :
    (schur T n μ).trace = (weyl (Fintype.card T) μ : ℂ) * specht μ :=
  schur_trace hμ

example (hμ : μ.card = n) (h : Branch μ ν) :
    (Bell.lastPort T n)ᴴ * ((1 : CMatrix T) ⊗ₖ schur T (n+1) ν) *
        Bell.lastPort T n * schur T n μ =
      ((weyl (Fintype.card T) ν : ℂ) /
        ((Fintype.card T : ℂ) * weyl (Fintype.card T) μ)) • schur T n μ :=
  Bell.lastPort_ratio hμ h

run_cmd do
  for n in [``partial_fractions, ``moments, ``cauchy_zero, ``corner_card,
    ``upward_sum, ``upward_resolvent, ``descend, ``Compression.swapBlock_value,
    ``Compression.transition, ``Bell.lastPort_swap, ``Bell.lastPort_partial, ``Bell.lastPort_trace,
    ``Bell.block_trace, ``Adds.weylR_up, ``Adds.weylR_down, ``removal_sum,
    ``specht_sum, ``specht_pos, ``path_multiplicity, ``weyl_cast,
    ``weyl_pos, ``schur_trace, ``height_zero, ``Bell.lastPort_ratio,
    ``hook_content, ``hook_ratio] do
    Verification.checkTheorem n
