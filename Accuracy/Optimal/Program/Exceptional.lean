import Accuracy.Optimal.Program.Observation

/-! # Integrated score of the common exceptional event -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k R : ℕ} [NeZero k] {τ η u : ℝ} {X : Type} [Fintype X]
  {D : Bit → CMatrix (Fin k)}
  {f : CMatrix (Data k) → X → ℂ} {p : Sample k → ℝ}

def exceptional (F : Rule k) (R : ℕ) (τ η u : ℝ) (D : Bit → CMatrix (Fin k)) :=
  {x : Sample k | Real.exp ((2+u)*R) ≤ scoreSum F R τ η (collectiveK x) D}

omit [NeZero k] in
theorem event_measurable (F : Rule k) (R : ℕ) (τ η u : ℝ) (D : Bit → CMatrix (Fin k)) :
    MeasurableSet (exceptional F R τ η u D) := by
  have h (g : Bit) (w : Fin k → ℂ) :
      Continuous (fun x : Sample k => realForm (diagBlock (collectiveK x) g) w) := by
    simp only [realForm,mulVec,dotProduct,diagBlock,Matrix.submatrix_apply,collectiveK_entry]
    fun_prop
  have hs : Continuous (fun x : Sample k => scoreSum F R τ η (collectiveK x) D) := by
    unfold scoreSum
    exact continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_const.mul (h g (F.sample j))).sub continuous_const).rexp
  exact measurableSet_le measurable_const hs.measurable

theorem event_weight (h : Observation f p) (F : Rule k) (R : ℕ) (hta : 0 ≤ τ) (htb : τ ≤ 1/4)
    (η u : ℝ) (D : Bit → CMatrix (Fin k)) :
    Real.exp ((2+u)*R) *
      (∫ x in exceptional F R τ η u D, p x ∂standard (Data k × Data k)) ≤
      shiftedCost F R τ η D (response f) := by
  have he := event_measurable F R τ η u D
  have hi := h.score F R hta htb η D
  rw [← hi.2,← integral_indicator he,← integral_const_mul]
  apply integral_mono ((h.normalization.1.indicator he).const_mul _) hi.1
  intro x
  dsimp only
  by_cases hx : x ∈ exceptional F R τ η u D
  · rw [Set.indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right hx (h.pos x)
  rw [Set.indicator_of_notMem hx,mul_zero]
  exact mul_nonneg (scoreSum_nonneg _ _ _ _ _ _) (h.pos x)

end QuantumSwitch.Accuracy.Optimal.Program
