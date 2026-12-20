import QuantumSwitch.Gaussian.ColumnRate
import QuantumSwitch.Gaussian.BlockMoment

/-! # Markov's inequality at twice the system dimension -/

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {L R : Type} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype R] [DecidableEq R]
    [Nonempty R] (A : R → Matrix L L ℂ)

theorem column_tail (K : Type) [Fintype K] [DecidableEq K] [Nonempty K]
    (ha : ∀ i, ‖A i‖ ≤ 1) (hl : Fintype.card L ≤ 2^Fintype.card R)
    (hr : Fintype.card R ≤ Fintype.card K) :
    (standard ((K × R) × K)).real {x | 16384 * Fintype.card K * Fintype.card R < ‖column A x‖^2} ≤
      Real.exp (-(Fintype.card K:ℝ)) := by
  let k := Fintype.card K
  let w : ℝ := 16384 * k * Fintype.card R
  have hw : 0 < w := by dsimp [w,k]; positivity
  have hd (x : Draw K R) : (‖column A x‖^2)^(2*k) ≤ (blockTrace A (2*k) x).re := by
    rw [← pow_mul]
    exact gram_trace_ge _ _
  have hi := (column_integrable A K (by dsimp [k]; positivity : 0 < 2*k)).re
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => le_trans (by positivity) (hd x))) hi (w^(2*k))
  apply le_of_mul_le_mul_left _ (pow_pos hw (2*k))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)).trans
    (h.trans ((block_moment A K ha).trans (column_rate hr hl)))
  intro x hx
  exact (pow_le_pow_left₀ hw.le (le_of_lt hx) _).trans (hd x)

end QuantumSwitch.Gaussian
