import Accuracy.Allocation.Test.HaarPhase
import Verification.Audit

/-! # Accuracy note S3.2, continuous phase tests and opened registers -/

open Matrix QIT MeasureTheory QuantumSwitch QuantumSwitch.Accuracy
open QuantumSwitch.Accuracy.Allocation QuantumSwitch.Accuracy.Allocation.Test
open QuantumSwitch.Accuracy.Allocation.Test.HaarPhase
open scoped Matrix.Norms.L2Operator ComplexConjugate

example {I : Type} [Fintype I] [DecidableEq I] {T : Register}
    (C : Layout I T) {A : Channel T T} {p : ℝ} {Z : CMatrix (Pair I)}
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z))
    (hp : 0 ≤ p) (hz : ‖Z‖ ≤ 1/2) :
    (∫ z : Circle, conj (z:ℂ) •
      (responseMap C (qSwitch A (Test.complete C.s (phaseOp C z)
        (phase_norm C z (Circle.norm_coe z)))).map -
       responseMap C (qSwitch A (Cut.certain C.s)).map) ∂Blocks.circleLaw) =
      ((p:ℂ) / (2 * Fintype.card (Pair I))) • Zᵀ :=
  ideal_fourier C hA hp hz

run_cmd do
  for n in [``coeff_one,``scalar_energy,``tagged_lower,``trial_coefficient,``trial_energy,
    ``trial_bound_circle,``discrepancy_sum,``discrepancy_mean,``opened_identity,``compare_estimate,
    ``opened_estimate,``response_on,``input_coefficient,``input_energy,``input_mean,``bell_input_identity,
    ``mode_odd,``mode_interference,``mode_cross,``mode_physical,``mode_ideal,``mode_matches_four,
    ``ideal_fourier] do
    Verification.checkTheorem n
