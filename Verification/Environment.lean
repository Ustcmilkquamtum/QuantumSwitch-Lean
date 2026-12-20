import Paper.Lower.Environment.Uniform
import Verification.Audit

/-! # S3.8. A single exceptional set before all choices of circuit -/

open QIT MeasureTheory QuantumSwitch QuantumSwitch.Paper.Lower

example {T : Register} [Nonempty T] {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    (ι : T ↪ T × R) (hr : 1000 ≤ Fintype.card R) (hk : Fintype.card R ≤ Fintype.card T) :
    ∃ S : Set (Haar.Frame (T × R)), MeasurableSet S ∧
      unitaryHaarMeasure.real S ≤ 65536 * Real.exp (-(Fintype.card T:ℝ)) ∧
      ∀ U ∉ S, Environment.Simultaneous (Pattern.block (Haar.cols ι U)) 65536 :=
  Environment.uniform_tails ι hr hk le_rfl

run_cmd do
  for n in [``Gaussian.word_pow_sum,``Gaussian.tensor_prod,``Gaussian.pack_trace,
    ``Gaussian.block_expansion,``Gaussian.block_mean,``Gaussian.pair_control,
    ``Gaussian.column_mean,``Gaussian.block_moment,``Gaussian.column_rate,
    ``Gaussian.column_tail,``Gaussian.pack_bound,``Gaussian.pack_tail,
    ``Gaussian.row_tail,``Environment.creation_gram,``Environment.creation_norm,
    ``Environment.rows_test,``Environment.cols_test,``Environment.rows_cols,
    ``Environment.row_bound,``Environment.col_bound,``Environment.symmetric_bound,
    ``Environment.alternating_bound,``Environment.row_tail,``Environment.column_tail,
    ``Environment.row_rate,``Environment.col_rate,``Environment.one_sided,
    ``Environment.window_loss,``Environment.haar_measurable,``Environment.haar_bad,
    ``Environment.uniform_tails] do
    Verification.checkTheorem n
