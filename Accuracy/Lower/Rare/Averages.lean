import Accuracy.Lower.Rare.Transfer
import Paper.Lower.Estimate.Regularity
import Paper.Lower.Estimate.Orders

/-!
# Three integrable quantities on the common pair of Haar frames

The normalized Gram overlap supplies the positive term. The operator
norm and extraction costs are bounded by the same orbit estimates as in
the fixed-error proof.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT MeasureTheory
open QuantumSwitch.Paper.Lower.Estimate (orderMass D₀ D₁ D₀_continuous D₁_continuous)
open QuantumSwitch.Haar (cols law OrbitBounds)
open scoped Matrix.Norms.L2Operator

variable {k n r : ℕ} [NeZero k] [NeZero r] (C : Protocol k n)
    (D : Positions n) (P : Probability) (N : Noise k r) (ι : ColumnMap k r)

abbrev distribution (k r : ℕ) [NeZero k] [NeZero r] := law (dims k r)

def signalValue (P : Probability) (N : Noise k r) (ι : ColumnMap k r) (X : Sample k r) : ℝ :=
  P.p^2 * (1-N.η.p)^2 * Paper.Lower.Estimate.cross (T := .dim k) (cols ι X.1) (cols ι X.2)

def normValue (ι : ColumnMap k r) (X : Sample k r) : ℝ :=
  1 + orderMass (T := .dim k) (cols ι X.1) (cols ι X.2)

def residual (m : ℕ) (X : Sample k r) :=
  (sample D P N ι X).error C m 1 + (sample D P N ι X).error C m 0

omit [NeZero k] [NeZero r] in
theorem signal_value (X : Sample k r) :
    signalValue P N ι X = (sample D P N ι X).magnitude^2 * (sample D P N ι X).cross.re := by
  simp only [signalValue,Paper.Lower.Estimate.cross,Experiment.magnitude,Experiment.cross,sample,
    Fintype.card_fin,mul_pow,div_pow]
  ring

omit [NeZero k] [NeZero r] in
theorem norm_value (X : Sample k r) :
    normValue ι X = (sample D P N ι X).expense := by
  simp only [normValue,orderMass,Experiment.expense,cost,Experiment.order,sample,
    one_ne_zero,ite_false,ite_true]
  ring

theorem signal_integrable :
    Integrable (signalValue P N ι) (distribution k r) :=
  (Paper.Lower.Estimate.cross_integrable (T := .dim k) ι).const_mul _

theorem norm_integrable : Integrable (normValue ι) (distribution k r) :=
  (integrable_const _).add (Paper.Lower.Estimate.order_integrable (T := .dim k) ι)

theorem error_integrable (m : ℕ) (b : Bit) :
    Integrable (fun X => (sample D P N ι X).error C m b) (distribution k r) := by
  rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
  · simp only [Experiment.error,Experiment.defect_zero]
    exact Haar.columns_integrable ι
      (fun W V => D₀ (T := .dim k) W V (coefficients C D P N 0 m))
      (D₀_continuous (T := .dim k) _)
  · simp only [Experiment.error,Experiment.defect_one]
    exact Haar.columns_integrable ι
      (fun W V => D₁ (T := .dim k) W V (coefficients C D P N 1 m))
      (D₁_continuous (T := .dim k) _)

theorem residual_integrable (m : ℕ) :
    Integrable (residual C D P N ι m) (distribution k r) :=
  (error_integrable C D P N ι m 1).add (error_integrable C D P N ι m 0)

theorem signal_average (hr : 2 ≤ r) :
    P.p^2 * (1-N.η.p)^2 * (1-2*((r:ℝ)/k)^2) ≤
      ∫ X, signalValue P N ι X ∂distribution k r := by
  unfold signalValue
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [Register.dim,Register.of,Fintype.card_fin] using
    Paper.Lower.Estimate.mean_cross (T := .dim k) ι (by simpa using hr)

theorem norm_average {A : ℝ} (ho : OrbitBounds ι A) :
    (∫ X, normValue ι X ∂distribution k r) ≤ 1 + 2*A := by
  unfold normValue
  rw [integral_add (integrable_const _) (Paper.Lower.Estimate.order_integrable (T := .dim k) ι),
    integral_const,Paper.Lower.Estimate.mean_order (T := .dim k) ι]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Haar.mean_order0 ho) (by norm_num))

theorem residual_average {A ε : ℝ} (h : Simulates C D ε) (he : ε ≤ P.p^4)
    (hr : 2 ≤ r) (ho : OrbitBounds ι A) (m : ℕ) :
    (∫ X, residual C D P N ι m X ∂distribution k r) ≤
      2 * (adjointCost A k r m * P.p^2) := by
  unfold residual
  rw [integral_add (error_integrable C D P N ι m 1) (error_integrable C D P N ι m 0),
    two_mul]
  exact add_le_add (extracted_error C P N 1 m h he hr ho) (extracted_error C P N 0 m h he hr ho)

end QuantumSwitch.Accuracy.Lower.Rare
