import Accuracy.Cut.Haar

/-!
# Haar averaging of the control estimate with all classical records

A separate trace-norm witness is chosen for each averaged difference.
All witnesses are evaluated at the same Haar element before applying
the pointwise estimate on the sum.
-/

open Matrix QIT MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

theorem integral_sum_bound {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype J] {A : J → Type}
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    (f : ∀ j, Ω → CMatrix (A j)) (hi : ∀ j, Integrable (f j) μ) {b : ℝ}
    (h : ∀ x, ∑ j, traceNorm (f j x) ≤ b) :
    ∑ j, traceNorm (∫ x, f j x ∂μ) ≤ b := by
  choose U hU using fun j => traceNorm_variational_exists_unitary_abs_trace (∫ x, f j x ∂μ)
  let L (j : J) := (traceTest (U j).val).toContinuousLinearMap
  have hL (j : J) : Integrable (fun x => L j (f j x)) μ := (L j).integrable_comp (hi j)
  calc
    _ ≤ ∑ j, ∫ x, ‖L j (f j x)‖ ∂μ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← hU]
      change ‖L j (∫ x, f j x ∂μ)‖ ≤ _
      rw [← (L j).integral_comp_comm (hi j)]
      exact norm_integral_le_integral_norm _
    _ = ∫ x, ∑ j, ‖L j (f j x)‖ ∂μ := (integral_finsetSum _ fun j _ => (hL j).norm).symm
    _ ≤ ∫ _x : Ω, b ∂μ := by
      apply integral_mono (integrable_finsetSum _ fun j _ => (hL j).norm) (integrable_const _)
      intro x
      exact (Finset.sum_le_sum fun j _ =>
        traceNorm_variational_unitary_abs_trace_le (f j x) (U j)).trans (h x)
    _ = b := by simp

variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] {Z : J → Type} [∀ j, Fintype (Z j)] [∀ j, DecidableEq (Z j)]
  (R S : ∀ j, CMatrix (I × Z j)) {b : ℝ}

theorem block_twirl
    (h : ∀ U, ∑ j, traceNorm (R j - orbitRef (S j) U) ≤ b) :
    ∑ j, traceNorm (R j - mixed I ⊗ₖ partialTraceA (S j)) ≤ b := by
  have hi (j : J) : Integrable (fun U => R j - orbitRef (S j) U) unitaryHaarMeasure :=
    (integrable_const _).sub (orbitRef_integrable _)
  have hh := integral_sum_bound _ hi h
  have he (j : J) : (∫ U, R j - orbitRef (S j) U ∂unitaryHaarMeasure) =
      R j - mixed I ⊗ₖ partialTraceA (S j) := by
    rw [integral_sub (integrable_const (R j)) (orbitRef_integrable (S j)),ref_twirl]
    simp
  simpa only [he] using hh

theorem block_decoupled
    (h : ∀ U, ∑ j, traceNorm (R j - orbitRef (S j) U) ≤ b) :
    ∑ j, traceNorm (decouple (R j)) ≤ 2*b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (block_twirl R S h) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have ht := decouple_bound (R j - mixed I ⊗ₖ partialTraceA (S j))
  rwa [decouple_sub, decouple_kron, center_mixed, Matrix.zero_kronecker, sub_zero] at ht

end QuantumSwitch.Accuracy.Cut
