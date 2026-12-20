import Accuracy.Score.Ensemble
import Accuracy.Score.Trace

/-! # The code marginal and its centered erasure response -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {K L : CMatrix I} {p : ℝ}

def code (K : CMatrix I) := (Fintype.card I : ℝ)⁻¹ • (Kᴴ * K)ᵀ

omit [DecidableEq I] in
theorem code_nonneg (K : CMatrix I) : 0 ≤ code K :=
  smul_nonneg (by positivity) (posSemidef_conjTranspose_mul_self K).transpose.nonneg

omit [DecidableEq I] in
theorem trace_mono {M N : CMatrix I} (h : M ≤ N) : M.trace.re ≤ N.trace.re := by
  have ht := (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
  rwa [Matrix.trace_sub, Complex.sub_re, sub_nonneg] at ht

theorem code_bounds (h : Test p K L) : p • mixed I ≤ code L ∧ code L ≤ (2*p) • mixed I := by
  have hl := transpose_mono h.lower
  have hu := transpose_mono h.upper
  rw [transpose_smul, transpose_one] at hl hu
  unfold code mixed
  rw [smul_comm p, smul_comm (2*p)]
  exact ⟨smul_le_smul_of_nonneg_left hl (by positivity),
    smul_le_smul_of_nonneg_left hu (by positivity)⟩

theorem code_sum (h : Test p K L) : code K + code L = mixed I := by
  rw [code, code, ← smul_add, ← Matrix.transpose_add, h.complete, sub_add_cancel, transpose_one]
  rfl

theorem prediction_eq (w : ℝ) (L : CMatrix I) :
    prediction w L = w • center (code L) := by
  rw [prediction, code, ← real_smul (Fintype.card I : ℝ)⁻¹, center_smul,
    ← real_smul w, smul_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv]

theorem prediction_one (L : CMatrix I) : prediction 1 L = center (code L) := by
  rw [prediction_eq, one_smul]

variable [Nonempty I]

theorem code_trace (h : Test p K L) :
    p ≤ (code L).trace.re ∧ (code L).trace.re ≤ 2*p := by
  obtain ⟨hl,hu⟩ := code_bounds h
  exact ⟨by simpa [real_trace_smul, mixed_trace] using trace_mono hl,
    by simpa [real_trace_smul, mixed_trace] using trace_mono hu⟩

theorem code_trace_sum (h : Test p K L) :
    (code K).trace.re + (code L).trace.re = 1 := by
  rw [← Complex.add_re, ← Matrix.trace_add, code_sum h, mixed_trace, Complex.one_re]

theorem center_mixed (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    center (mixed I) = 0 := by
  rw [center, scalar_eq, mixed_trace, one_smul, sub_self]

theorem complement_center (h : Test p K L) : center (code K) = -prediction 1 L := by
  rw [prediction_one, ← sub_eq_zero.mp (show mixed I - code L - code K = 0 by
    rw [← code_sum h, add_sub_cancel_right, sub_self]), center_sub, center_mixed, zero_sub]

theorem prediction_order (h : Test p K L) :
    prediction 1 L ≤ p • mixed I := by
  have ht := (Complex.nonneg_iff.mp (code_nonneg L).posSemidef.trace_nonneg).2
  have he : (code L).trace = (((code L).trace.re : ℝ) : ℂ) :=
    Complex.ext rfl ht.symm
  rw [prediction_one, center, scalar_eq, he, real_smul, sub_le_iff_le_add]
  refine (code_bounds h).2.trans ?_
  rw [← add_smul]
  exact smul_le_smul_of_nonneg_right (by linarith [(code_trace h).1]) (mixed_nonneg I)

theorem prediction_norm (h : Test p K L) :
    traceNorm (prediction 1 L) ≤ 4*p := by
  rw [prediction_one]
  refine (center_bound _).trans ?_
  rw [traceNorm_posSemidef_eq_trace_re _ (code_nonneg _).posSemidef]
  linarith [(code_trace h).2]

theorem prediction_distance (h : Test p K L) (a b : ℝ) :
    traceNorm (prediction a L - prediction b L) ≤ |a-b| * (4*p) := by
  rw [prediction_eq, prediction_eq, ← sub_smul, ← real_smul, trace_smul_norm, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((prediction_one L) ▸ prediction_norm h) (abs_nonneg _)

end QuantumSwitch.Accuracy.Score
