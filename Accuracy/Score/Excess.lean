import Accuracy.Score.Transport
import Accuracy.Score.Prediction

/-!
# The traceless approximation of a private failure state

Every equality is blockwise in the dephased record. The scalar reference
part is allowed to depend arbitrarily on the instrument.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I A : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {K L : CMatrix I} {p : ℝ}

def excess (L : CMatrix I) (B : CMatrix (I × A)) (W : CMatrix A) : CMatrix (I × A) :=
  decouple B - prediction 1 L ⊗ₖ W

omit [Nonempty I] in
theorem decouple_add (S B : CMatrix (I × A)) :
    decouple (S + B) = decouple S + decouple B := by
  rw [decouple, decouple, decouple, partialTraceA_add, Matrix.kronecker_add]
  abel

theorem excess_eq (h : Test p K L) (S B : CMatrix (I × A)) (W : CMatrix A) :
    excess L B W = decouple (S + B) - decouple (S - code K ⊗ₖ W) := by
  rw [excess, decouple_add, decouple_sub, decouple_kron, complement_center h,
    show (-prediction 1 L) ⊗ₖ W = -(prediction 1 L ⊗ₖ W) by ext; simp]
  abel

theorem excess_bound [Fintype A] [DecidableEq A] (h : Test p K L) (S B : CMatrix (I × A))
    (W : CMatrix A) :
    traceNorm (excess L B W) ≤
      traceNorm (decouple (S+B)) + 2 * traceNorm (S - code K ⊗ₖ W) := by
  rw [excess_eq h S]
  exact (distance_triangle ..).trans (add_le_add le_rfl (decouple_bound _))

omit [Nonempty I] in
theorem excess_marginal [Fintype A] (L : CMatrix I) (B : CMatrix (I × A))
    {W : CMatrix A} (hw : 0 ≤ W) :
    partialTraceB (excess L B W) =
      center (partialTraceB B) - prediction W.trace.re L := by
  have ht : W.trace = ((W.trace.re : ℝ) : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hw.posSemidef.trace_nonneg).2.symm
  have he : partialTraceB (prediction 1 L ⊗ₖ W) = W.trace • prediction 1 L := by
    ext i j
    simp [partialTraceB, Matrix.trace, Finset.mul_sum, mul_comm]
  rw [excess, partialTraceB_sub, he, marginal_decouple, ht, real_smul,
    prediction_one, prediction_eq, Complex.ofReal_re]

theorem failure_order (h : Test p K L) (B : CMatrix (I × A)) {W : CMatrix A}
    [Fintype A] (hw : 0 ≤ W) :
    B ≤ mixed I ⊗ₖ (partialTraceA B + p • W) + excess L B W := by
  have hn := kron_mono_left (prediction_order h) hw
  rw [Matrix.smul_kronecker, ← Matrix.kronecker_smul] at hn
  rw [excess, decouple, Matrix.kronecker_add]
  calc
    _ = mixed I ⊗ₖ partialTraceA B + prediction 1 L ⊗ₖ W +
      (B - mixed I ⊗ₖ partialTraceA B - prediction 1 L ⊗ₖ W) := by abel
    _ ≤ _ := add_le_add (add_le_add le_rfl hn) le_rfl

variable {m : ℕ}

theorem pulled_failure (h : Test p K L) (hp : 0 < p) {α β : ℝ} (ha : 0 < α)
    (hm : (m : ℝ) ≤ β * (Fintype.card I : ℝ)^2)
    {B : CMatrix (I × Words m I)} {W : CMatrix (Words m I)} (hb : 0 ≤ B) (hw : 0 ≤ W) :
    (pulled α L m * B).trace.re ≤
      p⁻¹ * (β / α * (B.trace.re + p * W.trace.re) + traceNorm (excess L B W)) := by
  rw [Matrix.trace_mul_comm]
  refine (pair_mono (failure_order h B hw) (pulled_nonneg h hp α m)).trans ?_
  rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.trace_mul_comm
    (mixed I ⊗ₖ _), mul_add]
  refine add_le_add ?_ ?_
  · have ht := pulled_mixed h hp ha hm (X := partialTraceA B + p • W)
      (add_nonneg (partialTraceA_posSemidef hb.posSemidef).nonneg (smul_nonneg hp.le hw))
    rw [Matrix.trace_add, partialTraceA_trace, Complex.add_re, real_trace_smul] at ht
    exact ht
  · exact (Complex.re_le_norm _).trans (dual_bound _ _ (by positivity) (pulled_norm h hp _ _))

end QuantumSwitch.Accuracy.Score
