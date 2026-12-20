import QuantumSwitch.Gaussian.LogColumnMoment
import QIT.States.TraceNorm.Spectral

/-! # Markov bound with h = d, including odd dimensions -/

open Matrix MeasureTheory Finset QIT
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
namespace QuantumSwitch.Gaussian

variable {L R : Type} [Fintype L] [DecidableEq L] [Nonempty L]
    [Fintype R] [DecidableEq R] [Nonempty R]
    (A : R → Matrix L L ℂ)

theorem gram_trace_all {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (X : Matrix I I ℂ) (p : ℕ) :
    (‖X‖^2)^p ≤ ((Xᴴ * X)^p).trace.re := by
  rw [← gram_norm,← hermitian_power (gram_star X)]
  have h := State.norm_le_trace_re_mul_norm_one_of_posSemidef
    ((posSemidef_conjTranspose_mul_self X).pow p)
  rwa [norm_one,mul_one] at h

theorem column_moment_160 (K : Type) [Fintype K] [DecidableEq K] [Nonempty K]
    (ha : ∀ i, ‖A i‖ ≤ 1) (hl : Fintype.card L ≤ 2^Fintype.card R)
    (hr : Fintype.card R ≤ Fintype.card K) :
    (∫ x, columnPower A (Fintype.card K) x ∂standard ((K × R) × K)) ≤
      (Fintype.card K:ℝ) * 160^Fintype.card K := by
  have h : (Fintype.card L:ℝ) ≤ 2^Fintype.card K := by
    exact_mod_cast hl.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  refine (column_moment_d A K ha).trans ((mul_le_mul_of_nonneg_right h
    (by positivity)).trans_eq ?_)
  rw [mul_left_comm,← mul_pow]
  norm_num

/-- Tail bound in (qe-column) before transfer to the polar factor.
The threshold t is the norm rather than its square. -/
theorem column_tail_160 (K : Type) [Fintype K] [DecidableEq K] [Nonempty K]
    (ha : ∀ i, ‖A i‖ ≤ 1) (hl : Fintype.card L ≤ 2^Fintype.card R)
    (hr : Fintype.card R ≤ Fintype.card K) {t : ℝ} (ht : 0 < t) :
    (standard ((K × R) × K)).real {x | t < ‖normalizedColumn A x‖} ≤
      (Fintype.card K:ℝ) * (160/t^2)^Fintype.card K := by
  let d := Fintype.card K
  have hd (x : Draw K R) : (‖normalizedColumn A x‖^2)^d ≤ columnPower A d x :=
    gram_trace_all _ _
  have hi := column_power_integrable A K (p := d) Fintype.card_pos
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => le_trans (by positivity) (hd x))) hi ((t^2)^d)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)).trans
    (h.trans (column_moment_160 A K ha hl hr))
  intro x hx
  exact (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ ht.le (le_of_lt hx) _) _).trans (hd x)

end QuantumSwitch.Gaussian
