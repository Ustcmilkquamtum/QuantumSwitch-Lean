import Accuracy.Score.Order
import Accuracy.Score.Center

/-! # Trace-norm bookkeeping for removing the scalar reference component -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

theorem trace_le (X : CMatrix I) : ‖X.trace‖ ≤ traceNorm X := by
  simpa using dual_bound X 1 zero_lt_one (TwoSided.opNorm_one_le _)

theorem abs_real_trace_le (X : CMatrix I) : |X.trace.re| ≤ traceNorm X :=
  (Complex.abs_re_le_norm _).trans (trace_le _)

theorem distance_rev (X Y : CMatrix I) : traceNorm (X - Y) = traceNorm (Y-X) := by
  rw [← traceNorm_neg, neg_sub]

theorem distance_triangle (X Y : CMatrix I) : traceNorm (X - Y) ≤ traceNorm X + traceNorm Y := by
  simpa [sub_eq_add_neg] using traceNorm_add_le X (-Y)

theorem trace_smul_norm (z : ℂ) (X : CMatrix I) : traceNorm (z • X) = ‖z‖ * traceNorm X := by
  obtain ⟨U,hU⟩ := traceNorm_variational_exists_unitary_abs_trace (z • X)
  obtain ⟨V,hV⟩ := traceNorm_variational_exists_unitary_abs_trace X
  apply le_antisymm
  · rw [← hU, Matrix.smul_mul, Matrix.trace_smul, Complex.abs, _root_.norm_smul]
    exact mul_le_mul_of_nonneg_left (traceNorm_variational_unitary_abs_trace_le X U)
      (norm_nonneg z)
  · have h := traceNorm_variational_unitary_abs_trace_le (z • X) V
    rw [Matrix.smul_mul, Matrix.trace_smul, Complex.abs, _root_.norm_smul] at h
    rw [← hV]
    exact h

theorem sqrt_kron {X : CMatrix I} {Y : CMatrix A} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    CFC.sqrt (X ⊗ₖ Y) = CFC.sqrt X ⊗ₖ CFC.sqrt Y := by
  rw [CFC.sqrt_eq_iff _ _ (kron_nonneg hx hy)
    (kron_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _)), ← Matrix.mul_kronecker_mul,
    CFC.sqrt_mul_sqrt_self _ hx, CFC.sqrt_mul_sqrt_self _ hy]

theorem norm_kron (X : CMatrix I) (Y : CMatrix A) :
    traceNorm (X ⊗ₖ Y) = traceNorm X * traceNorm Y := by
  rw [traceNorm, traceNorm, traceNorm, psdSqrt, psdSqrt, psdSqrt, conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, sqrt_kron (posSemidef_conjTranspose_mul_self _).nonneg
      (posSemidef_conjTranspose_mul_self _).nonneg, Matrix.trace_kronecker, Complex.mul_re]
  have hx := (Complex.nonneg_iff.mp (CFC.sqrt_nonneg (Xᴴ*X)).posSemidef.trace_nonneg).2
  simp [← hx]

def mixed (I : Type) [Fintype I] [DecidableEq I] : CMatrix I :=
  (Fintype.card I : ℝ)⁻¹ • (1 : CMatrix I)

omit [DecidableEq A] in
def decouple (X : CMatrix (I × A)) : CMatrix (I × A) :=
  X - mixed I ⊗ₖ partialTraceA X

theorem mixed_nonneg (I : Type) [Fintype I] [DecidableEq I] : 0 ≤ mixed I :=
  smul_nonneg (by positivity) zero_le_one

theorem mixed_trace (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (mixed I).trace = 1 := by
  rw [mixed, ← real_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem mixed_norm (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    traceNorm (mixed I) = 1 := by
  rw [traceNorm_posSemidef_eq_trace_re _ (mixed_nonneg _).posSemidef, mixed_trace, Complex.one_re]

theorem scalar_eq (X : CMatrix I) : scalar X = X.trace • mixed I := by
  rw [scalar, mixed, ← real_smul, smul_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_mul_inv]

theorem center_bound [Nonempty I] (X : CMatrix I) : traceNorm (center X) ≤ 2 * traceNorm X := by
  rw [center, scalar_eq]
  refine (distance_triangle _ _).trans ?_
  rw [trace_smul_norm, mixed_norm, mul_one, two_mul]
  exact add_le_add le_rfl (trace_le _)

theorem decouple_bound [Nonempty I] (X : CMatrix (I × A)) :
    traceNorm (decouple X) ≤ 2 * traceNorm X := by
  rw [decouple]
  refine (distance_triangle _ _).trans ?_
  rw [norm_kron, mixed_norm, one_mul, two_mul]
  exact add_le_add le_rfl (traceNorm_partialTraceA_le_matrix _)

omit [Fintype A] [DecidableEq A] in
theorem decouple_sub (X Y : CMatrix (I × A)) :
    decouple (X - Y) = decouple X - decouple Y := by
  rw [decouple, decouple, decouple, partialTraceA_sub, kron_sub]
  abel

omit [Fintype A] [DecidableEq A] in
theorem decouple_kron (X : CMatrix I) (Y : CMatrix A) :
    decouple (X ⊗ₖ Y) = center X ⊗ₖ Y := by
  have he : partialTraceA (X ⊗ₖ Y) = X.trace • Y := by
    ext a b
    simp [partialTraceA, Matrix.trace, Finset.sum_mul]
  rw [decouple, he, center, scalar_eq, sub_kron, Matrix.smul_kronecker, Matrix.kronecker_smul]

omit [DecidableEq A] in
theorem marginal_decouple (X : CMatrix (I × A)) :
    partialTraceB (decouple X) = center (partialTraceB X) := by
  have he : partialTraceB (mixed I ⊗ₖ partialTraceA X) = (partialTraceA X).trace • mixed I := by
    ext a b
    simp [partialTraceB, Matrix.trace, Finset.mul_sum, mul_comm]
  rw [decouple, partialTraceB_sub, he, center, scalar_eq, partialTraceA_trace, partialTraceB_trace]

end QuantumSwitch.Accuracy.Score
