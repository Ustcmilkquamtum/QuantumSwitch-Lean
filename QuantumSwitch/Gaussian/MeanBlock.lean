import QuantumSwitch.Gaussian.BlockBound
import QuantumSwitch.Gaussian.SmallSet

/-! # The sum of squared block norms in expectation -/

open QIT Matrix MeasureTheory Finset QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K R : Type} [Fintype R] [Fintype K] [DecidableEq K] [DecidableEq R]
  [Nonempty K] [Nonempty R] (ι : K ↪ K × R)

theorem mean_block_bound (hr : 1000 ≤ Fintype.card R) (hk : Fintype.card R ≤ Fintype.card K) :
    meanBlock ι ≤ 1603 := by
  have hi := (blockCost_continuous ι).integrable_of_hasCompactSupport
    (μ := unitaryHaarMeasure) (HasCompactSupport.of_compactSpace _)
  refine (exceptional hi (row_bad_measurable ι) (by norm_num : (0:ℝ) ≤ 1600)
    (fun V hv => controlled_blockCost (not_not.mp hv))
    (fun V => iso_blockCost (cols_iso ι V))).trans ?_
  have he := mul_le_mul_of_nonneg_right (row_tail ι hr hk)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card K))
  linarith [small_tail (Fintype.card K)]

end QuantumSwitch.Gaussian
