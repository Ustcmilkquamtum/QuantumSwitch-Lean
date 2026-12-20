import QuantumSwitch.Gaussian.LogGram
import Verification.Audit

/-! # Supplement S3.5 with the single sphere net and p = 2⌈log r⌉ -/

open QuantumSwitch QuantumSwitch.Gaussian Matrix MeasureTheory Real
open scoped Matrix.Norms.L2Operator

example (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] {t : ℝ} (ht : 64 ≤ t) :
    (standard (I × I)).real {x | t < ‖(Fintype.card I : ℝ)⁻¹ •
      ((array x)ᴴ * array x)‖} ≤ exp (-(Fintype.card I:ℝ)*t/16) :=
  single_net_tail I ht

example (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (h : 2 ≤ Fintype.card I) :
    let p := 2 * ⌈Real.log (Fintype.card I : ℝ)⌉₊
    (∫ x, ((sampleCovariance x)^p).trace.re ∂standard (I × I)) ≤ (Fintype.card I:ℝ) * 80^p := by
  rw [← logHalf_eq h]
  exact log_covariance_moment I

example (K R : Type) [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
    [Nonempty K] [Nonempty R] (h : Fintype.card R ≤ Fintype.card K) :
    (∫ z, ‖centeredGram z‖ / (Fintype.card K:ℝ)^3 ∂doubles ((K × R) × K)) ≤
      80^2 * exp 1 * ((Fintype.card R:ℝ) / Fintype.card K) :=
  log_centered_normalized h

run_cmd do
  for n in [``row_exponential,``half_net,``single_net_mgf,``half_net_cost,
    ``single_net_tail_raw,``single_net_tail,``tail_power_envelope,``covariance_power,
    ``covariance_factorial,``single_net_moment,``logHalf_eq,``logHalf_large,
    ``log_factorial,``log_power_cost,``log_covariance_moment,``log_loop_bound,
    ``log_trace_expectation,``log_centered_normalized,``log_gaussian_bound,
    ``log_gram_polar,``logConstant_pos,``log_gram_bound] do
    Verification.checkTheorem n
