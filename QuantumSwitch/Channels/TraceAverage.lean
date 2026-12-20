import QIT.Channels.Diamond
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Trace distance after averaging

The order of averaging and taking the trace norm matters. For the upper
bound we control the trace distance of two Bochner means by a common
pointwise bound. The proof uses a trace-norm dual witness chosen at the mean.
-/

namespace QuantumSwitch

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {Ω A : Type} [MeasurableSpace Ω] [Fintype A] [DecidableEq A]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Pair a matrix with a fixed unitary. -/
def traceTest (U : CMatrix A) : CMatrix A →ₗ[ℂ] ℂ where
  toFun X := (X * U).trace
  map_add' X Y := by rw [Matrix.add_mul, Matrix.trace_add]
  map_smul' z X := by simp

theorem traceNorm_integral_le {f : Ω → CMatrix A} {c : ℝ}
    (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, traceNorm (f x) ≤ c) :
    traceNorm (∫ x, f x ∂μ) ≤ c := by
  obtain ⟨U,hU⟩ := traceNorm_variational_exists_unitary_abs_trace (∫ x, f x ∂μ)
  let F := (traceTest U.val).toContinuousLinearMap
  have h' : ∀ᵐ x ∂μ, ‖F (f x)‖ ≤ c :=
    h.mono fun x hx => (traceNorm_variational_unitary_abs_trace_le (f x) U).trans hx
  rw [← hU]
  change ‖F (∫ x, f x ∂μ)‖ ≤ c
  rw [← F.integral_comp_comm hf]
  simpa using (norm_integral_le_of_norm_le_const (f := fun x => F (f x)) h')

/-- A fixed linear processing of a mean commutes with averaging. The
comparison target may also vary with the draw. -/
theorem traceNorm_processed_mean_le {B : Type} [Fintype B] [DecidableEq B]
    (F : MatrixMap A B) {f : Ω → CMatrix A} {g : Ω → CMatrix B} {c : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ x, traceNorm (F (f x) - g x) ≤ c) :
    traceNorm (F (∫ x, f x ∂μ) - ∫ x, g x ∂μ) ≤ c := by
  let L := F.toContinuousLinearMap
  have hL : Integrable (fun x => L (f x)) μ := L.integrable_comp hf
  change traceNorm (L (∫ x, f x ∂μ) - ∫ x, g x ∂μ) ≤ c
  rw [← L.integral_comp_comm hf, ← integral_sub hL hg]
  exact traceNorm_integral_le (hL.sub hg) (Filter.Eventually.of_forall h)

/-- A fixed target is a special case. -/
theorem traceNorm_processed_const_le {B : Type} [Fintype B] [DecidableEq B]
    (F : MatrixMap A B) {f : Ω → CMatrix A} (Y : CMatrix B) {c : ℝ}
    (hf : Integrable f μ) (h : ∀ x, traceNorm (F (f x) - Y) ≤ c) :
    traceNorm (F (∫ x, f x ∂μ) - Y) ≤ c := by
  simpa using traceNorm_processed_mean_le F hf (integrable_const Y) h

/-- A uniform bound is preserved when both outputs are averaged with the
same probability distribution. No assumption is made about the sign of ε. -/
theorem state_distance_of_mean_le {f g : Ω → State A} {ρ σ : State A} {ε : ℝ}
    (hf : Integrable (fun x => (f x).matrix) μ) (hg : Integrable (fun x => (g x).matrix) μ)
    (hρ : ρ.matrix = ∫ x, (f x).matrix ∂μ) (hσ : σ.matrix = ∫ x, (g x).matrix ∂μ)
    (h : ∀ᵐ x ∂μ, (f x).normalizedTraceDistance (g x) ≤ ε) :
    ρ.normalizedTraceDistance σ ≤ ε := by
  have hbound : ∀ᵐ x ∂μ, traceNorm ((f x).matrix - (g x).matrix) ≤ 2 * ε := by
    refine h.mono fun x hx => ?_
    change (1/2 : ℝ) * traceNorm ((f x).matrix - (g x).matrix) ≤ ε at hx
    linarith
  have hmean := traceNorm_integral_le (hf.sub hg) hbound
  simp only [Pi.sub_apply] at hmean
  rw [integral_sub hf hg, ← hρ, ← hσ] at hmean
  change (1/2 : ℝ) * traceNorm (ρ.matrix - σ.matrix) ≤ ε
  linarith

end

end QuantumSwitch
