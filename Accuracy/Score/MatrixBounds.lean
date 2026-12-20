import Accuracy.Score.Cutoff

/-! # Operator and trace norm tests used by the score functional -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix MeasureTheory Metric QIT Gaussian TwoSided
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
theorem opNorm_unit_transpose (A : CMatrix I) (h : ‖A‖ ≤ 1) : ‖Aᵀ‖ ≤ 1 := by
  have ha := (opNorm_le_one_iff_gram_le_one Aᴴ).mp (by rwa [l2_opNorm_conjTranspose])
  rw [conjTranspose_conjTranspose, Matrix.le_iff] at ha
  rw [opNorm_le_one_iff_gram_le_one, Matrix.le_iff, conjTranspose_transpose_eq_transpose_conjTranspose,
    ← transpose_mul, ← transpose_one (n := I), ← transpose_sub]
  exact ha.transpose

omit [Nonempty I] in
theorem scale_unit {A : CMatrix I} {b : ℝ} (hb : 0 < b) :
    ‖A‖ ≤ b ↔ ‖(b : ℂ)⁻¹ • A‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hb.le, inv_mul_le_iff₀ hb,
    mul_one]

omit [Nonempty I] in
theorem opNorm_transpose_le {A : CMatrix I} {b : ℝ} (hb : 0 < b) (ha : ‖A‖ ≤ b) :
    ‖Aᵀ‖ ≤ b := by
  rw [scale_unit hb, ← transpose_smul]
  exact opNorm_unit_transpose _ ((scale_unit hb).mp ha)

omit [Nonempty I] in
theorem dual_bound (A B : CMatrix I) {b : ℝ} (hb : 0 < b) (h : ‖B‖ ≤ b) :
    ‖(A * B).trace‖ ≤ b * traceNorm A := by
  have he := traceNorm_variational_contraction_abs_trace_le A _
    ((opNorm_le_one_iff_gram_le_one _).mp ((scale_unit hb).mp h))
  rw [Matrix.mul_smul, trace_smul, Complex.abs, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hb.le, inv_mul_le_iff₀ hb] at he
  exact he

theorem opNorm_entries (A : CMatrix I) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, ‖A i j‖ ≤ b) :
    ‖A‖ ≤ (Fintype.card I : ℝ) * b := by
  apply le_of_sq_le_sq _ (by positivity)
  have he := State.norm_le_trace_re_mul_norm_one_of_posSemidef
    (posSemidef_conjTranspose_mul_self A)
  rw [norm_one, mul_one, l2_opNorm_conjTranspose_mul_self] at he
  rw [sq]
  refine he.trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.conj_mul', Complex.re_sum, ← Complex.ofReal_pow,
    Complex.ofReal_re]
  calc
    _ ≤ ∑ _i : I, ∑ _j : I, b^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h j i) 2
    _ = _ := by simp; ring

omit [Nonempty I] in
theorem single_contract (i j : I) : ‖Matrix.single i j (1 : ℂ)‖ ≤ 1 := by
  have he : Matrix.single j j (1 : ℂ) ≤ 1 := by
    change (POVM.coordinate I).effects j ≤ 1
    rw [← (POVM.coordinate I).sum_eq_one]
    exact Finset.single_le_sum (fun k _ => nonneg_iff_posSemidef.mpr
      ((POVM.coordinate I).pos k)) (Finset.mem_univ j)
  rw [opNorm_le_one_iff_gram_le_one]
  simpa [Matrix.conjTranspose_single] using he

end QuantumSwitch.Accuracy.Score
