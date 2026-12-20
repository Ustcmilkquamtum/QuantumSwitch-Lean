import QuantumSwitch.Gaussian.PackRight
import QuantumSwitch.Gaussian.ColumnTail
import QuantumSwitch.Gaussian.BlockBound

/-! # Transfer the operator column tail from independent Gaussians to a Haar frame -/

open QIT MeasureTheory Matrix QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {L K R : Type} [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R] [Nonempty K] [Nonempty L] [Nonempty R]
    (A : R → Matrix L L ℂ) (ι : K ↪ K × R)

omit [Nonempty K] [Nonempty L] [Nonempty R] in
theorem column_closed (C : ℝ) :
    IsClosed {U : Frame (K × R) | ‖pack A (opBlock (cols ι U))‖^2 ≤ C} :=
  isClosed_le (((pack_continuous A).comp (continuous_cols ι)).norm.pow 2) continuous_const

theorem pack_tail (ha : ∀ i, ‖A i‖ ≤ 1) (hl : Fintype.card L ≤ 2^Fintype.card R)
    (hr : 1000 ≤ Fintype.card R) (hk : Fintype.card R ≤ Fintype.card K) :
    unitaryHaarMeasure.real {U : Frame (K × R) | ¬ ‖pack A (opBlock (cols ι U))‖^2 ≤ 65536} ≤
      3 * Real.exp (-(Fintype.card K:ℝ)) := by
  refine le_trans (transfer ι _ (column_closed A ι _).measurableSet.compl
    {x | 16384 * Fintype.card K * Fintype.card R < ‖column A x‖^2} ?_) ?_
  · intro U x hx B he hb
    apply not_not.mpr
    change ‖pack A (opBlock (cols ι U))‖^2 ≤ 65536
    rw [he]
    exact pack_bound A (array x) B (le_of_not_gt hx) hb
  · rw [Fintype.card_prod]
    exact (add_le_add (column_tail A K ha hl hk) (rate_radius hr)).trans_eq (by ring)

end QuantumSwitch.Gaussian
