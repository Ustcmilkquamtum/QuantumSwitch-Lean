import Paper.Lower.Environment.Degree
import Verification.Audit

/-! # Supplement S3.8, exterior column, Gaussian trace degree d -/

open QuantumSwitch QuantumSwitch.Gaussian QuantumSwitch.Paper.Lower.Environment
open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {T : Register} [Nonempty T] {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]

example (hk : Fintype.card R ≤ Fintype.card T) {t : ℝ} (ht : 0 < t) :
    (standard ((T × R) × T)).real {x | t < ‖normalizedColumn (creation R) x‖} ≤
      (Fintype.card T:ℝ) * (160/t^2)^Fintype.card T :=
  exterior_tail hk ht

example (ι : T ↪ T × R) (hr : 1000 ≤ Fintype.card R)
    (hk : Fintype.card R ≤ Fintype.card T) :
    unitaryHaarMeasure.real {U : Haar.Frame (T × R) |
      ¬ ‖∑ i, Matrix.kronecker (creation R i) (Paper.Lower.Pattern.block (Haar.cols ι U) i)‖^2 ≤
        5184} ≤ 3 * Real.exp (-(Fintype.card T:ℝ)) :=
  exterior_polar ι hr hk

run_cmd do
  for n in [``column_power_scale,``column_power_integrable,``column_wick_raw,``column_wick,
    ``column_moment_d,``gram_trace_all,``column_moment_160,``column_tail_160,
    ``normalized_column_norm,``normalized_column_bound,``pack_tail_160,``column_rate_160,
    ``pack_tail_d,``exterior_wick,``exterior_moment,``exterior_tail,``exterior_polar,``haar_bad_d] do
    Verification.checkTheorem n
