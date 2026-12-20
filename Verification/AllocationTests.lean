import Accuracy.Allocation.Test.Theorem
import Verification.Audit

/-! # Verification of the six bounds in the marked experiment (Draft 2 S3.2) -/

open Matrix QIT QuantumSwitch
open QuantumSwitch.Accuracy.Allocation QuantumSwitch.Accuracy.Score
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε p : ℝ} {Z : CMatrix (Pair I)} (hs : c.Simulates ε) (hQ : Physical.Realizes c A Q)
  (hN : 0 < N) (C : Layout I T) (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z))
  (hΓ : (L Z)ᴴ * L Z = Γ Z) (hp : 0 ≤ p) (hε : 0 < ε)

include hs hQ hN hA hΓ hp hε in
example :
    traceNorm (response C Q - ((p : ℂ) / (Fintype.card (I × I) : ℂ)) • Zᵀ) ≤
      88 * (N:ℝ)^2 * ε + 16 * N * Real.sqrt ε :=
  Test.response_estimate hs hQ (Physical.positive_selection c A hN) hε C hA hΓ hp

include hs hQ hN hA hε in
example (d : Color) :
    ∑ j, mass (h C Q d j - shared (g C Q d j)) ≤ 16 * N * ε :=
  Test.open_estimate hs (Test.subrealizes hQ) (Physical.positive_selection c A hN) C hA d

include hs hQ hN hA hp hε in
example (b₀ : Fin 2) (d : Color) :
    ∑ j, mass (inserted C Q b₀ d j -
      predicted C p b₀ d (a C Q d j) (b C Q d j) (g C Q d j)) ≤ 128 * N * ε :=
  Test.residual hs (Test.subrealizes hQ) (Physical.positive_selection c A hN) C hA hε.le hp b₀ d

run_cmd do
  for n in [``Test.expanded,``Test.subrealizes,``Test.selection,
    ``Test.mix_value,``Test.complete_map,``Test.certain_map,
    ``Test.reset_pair,``Test.empty_test,``Test.compare,
    ``Test.forbidden,``Test.bell_norm,``Test.data_estimate,
    ``Test.tilted_data,``Test.replace_estimate,``Test.outside_probe,
    ``Test.outside_estimate,``Test.lost_bound,``Test.rest_agreement,
    ``Test.data_agreement,``Test.residual_entry,``Test.residual_mass,
    ``Test.insert_norm,``Test.insert_ideal,``Test.rejected_bound,
    ``Test.data_trace,``Test.variance_le,``Test.variance_test,
    ``Test.residual,``Test.rot_partial,``Test.trial_norm,
    ``Test.trial_ideal,``Test.trial_bound,``Test.extract,
    ``Test.diff_bound,``Test.combine_mean,``Test.coeff_bound,
    ``Test.open_mass,``Test.open_estimate,``Test.responseMap_close,
    ``Test.responseMap_kraus,``Test.reset_test,``Test.reset_bound,
    ``Test.marked_close,``Test.isolate,``Test.phase_norm,
    ``Test.four_interference,``Test.four_bound,``Test.four_physical,
    ``Test.four_ideal,``Test.ideal_formula,``Test.retained_response,
    ``Test.direct_distance,``Test.flag_partial,``Test.transfer_response,
    ``Test.response_estimate,``Test.tests] do
    Verification.checkTheorem n
