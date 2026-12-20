import QuantumSwitch.Haar.SwapMoments

/-!
# A positive interference term for the two Kraus orders

Their Gram matrices need not be independent. The nonnegativity of the
Hilbert--Schmidt square of their sum minus twice the identity suffices.
-/

open QIT Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate ComplexOrder
noncomputable section
namespace QuantumSwitch.Haar

variable {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]

namespace Swap

theorem cross_bound {A B : CMatrix (R × R)} (ha : Aᴴ = A) (hb : Bᴴ = B)
    (hta : A.trace = (Fintype.card R : ℂ)^2) (htb : B.trace = (Fintype.card R : ℂ)^2) :
    4 * (Fintype.card R : ℝ)^2 ≤
      (A * A).trace.re + (B * B).trace.re + 2 * (A * B).trace.re := by
  have h := (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self (A + B - 1 - 1)).trace_nonneg).1
  have hc : (1 : CMatrix (R × R)).trace = (Fintype.card R : ℂ)^2 := by
    rw [Matrix.trace_one,Fintype.card_prod,Nat.cast_mul,sq]
  have hc' : ((Fintype.card R : ℂ)^2).re = (Fintype.card R : ℝ)^2 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.ofReal_re]
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_add,ha,hb,
    Matrix.conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_one,Matrix.one_mul,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_mul_comm B A,
    hta,htb,hc,Complex.add_re,Complex.sub_re,hc'] at h
  linarith

variable (ι : K ↪ K × R)

omit [DecidableEq K] [DecidableEq R] in
theorem gram_change (W V : StiefelArray K R) :
    gram1 W V = (gram0 V W).submatrix Prod.swap Prod.swap := rfl

omit [DecidableEq K] [DecidableEq R] in
theorem traces (W V : StiefelArray K R) :
    (gram1 W V).trace = (gram0 V W).trace :=
  (Equiv.prodComm R R).sum_comp fun p => gram0 V W p p

omit [DecidableEq K] [DecidableEq R] in
theorem squares (W V : StiefelArray K R) :
    (gram1 W V * gram1 W V).trace = (gram0 V W * gram0 V W).trace := by
  rw [gram_change]
  have he := Matrix.submatrix_mul_equiv (gram0 V W) (gram0 V W)
    Prod.swap (Equiv.prodComm R R) Prod.swap
  change ( ((gram0 V W).submatrix Prod.swap (Equiv.prodComm R R)) *
    ((gram0 V W).submatrix (Equiv.prodComm R R) Prod.swap) ).trace = _
  rw [he]
  exact (Equiv.prodComm R R).sum_comp fun p => (gram0 V W * gram0 V W) p p

variable [Nonempty K] [Nonempty R]

omit [Nonempty R] in
theorem pointwise (X : Pairs (K × R)) :
    4 * (Fintype.card R : ℝ)^2 ≤
      (forward ι X * forward ι X).trace.re + (backward ι X * backward ι X).trace.re +
        2 * (forward ι X * backward ι X).trace.re := by
  apply cross_bound
  · simp only [forward,gram0,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  · simp only [backward,gram1,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  · exact gram_trace _ _ (cols_iso ι X.1) (cols_iso ι X.2)
  · exact (traces _ _).trans (gram_trace _ _ (cols_iso ι X.2) (cols_iso ι X.1))

theorem same_moment :
    (∫ X, (backward ι X * backward ι X).trace.re ∂law (K × R)) =
      ∫ X, (forward ι X * forward ι X).trace.re ∂law (K × R) := by
  rw [← integral_prod_swap]
  exact integral_congr_ae (Filter.Eventually.of_forall fun X => congrArg Complex.re
    (squares (cols ι X.2) (cols ι X.1)))

theorem cross_integrable :
    Integrable (fun X => (forward ι X * backward ι X).trace.re) (law (K × R)) :=
  (((forward_continuous ι).matrix_mul (backward_continuous ι)).matrix_trace
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).re

theorem lower (hr : 2 ≤ Fintype.card R) :
    (Fintype.card R : ℝ)^2 * (1-2*((Fintype.card R : ℝ)/Fintype.card K)^2) ≤
      ∫ X, (forward ι X * backward ι X).trace.re ∂law (K × R) := by
  have h0 : Integrable (fun X => (forward ι X * forward ι X).trace.re) (law (K × R)) :=
    (forward_integrable ι).re
  have h1 : Integrable (fun X => (backward ι X * backward ι X).trace.re) (law (K × R)) :=
    (((backward_continuous ι).matrix_mul (backward_continuous ι)).matrix_trace
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).re
  have h2 := (cross_integrable ι).const_mul 2
  have h := integral_mono (integrable_const _) ((h0.add h1).add h2) (pointwise ι)
  rw [integral_add' (h0.add h1) h2,integral_add' h0 h1,integral_const_mul (2:ℝ),same_moment,
    exact_moment ι hr,integral_const] at h
  simp only [Measure.real, measure_univ, ENNReal.toReal_one,one_smul] at h
  have hk : 1 ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hr' : 2 ≤ (Fintype.card R : ℝ) := by exact_mod_cast hr
  linarith only [h,moment_bound hk hr']

end Swap

/-- Joint Gram overlap of the two logical orders, including both Haar averages. -/
theorem gram_cross [Nonempty K] [Nonempty R] (ι : K ↪ K × R) (hr : 2 ≤ Fintype.card R) :
    (Fintype.card R : ℝ)^2 * (1-2*((Fintype.card R : ℝ)/Fintype.card K)^2) ≤
      ∫ X : Pairs (K × R),
        (gram0 (cols ι X.1) (cols ι X.2) * gram1 (cols ι X.1) (cols ι X.2)).trace.re
          ∂law (K × R) :=
  Swap.lower ι hr

end QuantumSwitch.Haar
