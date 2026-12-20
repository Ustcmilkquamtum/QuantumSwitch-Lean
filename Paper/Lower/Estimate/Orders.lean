import Paper.Lower.Estimate.Plan
import QuantumSwitch.Haar.Purity
import QuantumSwitch.Gaussian.Comparison

/-!
# Averaged signal and both operator norms
-/

namespace QuantumSwitch.Paper.Lower.Estimate

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

variable {T : Register} {R : Type} [Fintype R] [DecidableEq R] [Nonempty T] [Nonempty R]
  (ι : T ↪ T × R)

theorem cross_integrable :
    Integrable (fun X : Pairs (T × R) => cross (cols ι X.1) (cols ι X.2)) (law (T × R)) :=
  (Haar.Swap.cross_integrable ι).div_const _

theorem order_integrable :
    Integrable (fun X : Pairs (T × R) => orderMass (cols ι X.1) (cols ι X.2)) (law (T × R)) :=
  (Gaussian.order_integrable ι).add (Haar.columns_integrable ι (fun W V => ‖order1 W V‖^2)
    (Haar.order1_continuous.norm.pow 2))

theorem mean_cross (hr : 2 ≤ Fintype.card R) :
    1 - 2*((Fintype.card R : ℝ) / Fintype.card T)^2 ≤
      ∫ X : Pairs (T × R), cross (cols ι X.1) (cols ι X.2) ∂law (T × R) := by
  unfold cross
  rw [integral_div,le_div_iff₀ (by positivity),mul_comm]
  exact Haar.gram_cross ι hr

theorem mean_order :
    (∫ X : Pairs (T × R), orderMass (cols ι X.1) (cols ι X.2) ∂law (T × R)) =
      2 * Gaussian.meanOrder ι := by
  unfold orderMass
  rw [integral_add (Gaussian.order_integrable ι)
    (Haar.columns_integrable ι (fun W V => ‖order1 W V‖^2) (Haar.order1_continuous.norm.pow 2)),
    two_mul]
  apply congrArg (Gaussian.meanOrder ι + ·)
  rw [← integral_prod_swap]
  exact integral_congr_ae (Filter.Eventually.of_forall fun X =>
    congrArg (· ^ 2) (Haar.order1_norm (cols ι X.2) (cols ι X.1)))

end

end QuantumSwitch.Paper.Lower.Estimate
