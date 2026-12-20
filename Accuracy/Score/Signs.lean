import Accuracy.Score.Variation

/-! # Opposite one-sided bounds on the erasure and success derivatives -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I B : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype B] {m : ℕ}

theorem bellInsert_nonneg {M : CMatrix I} (hM : M.PosDef) (m : ℕ) :
    0 ≤ bellInsert M m := by
  have hd := hM.inv.posSemidef.nonneg
  have hm := hM.posSemidef.nonneg
  rw [bell_transfer _ _ (inv_mul hM), ← Complex.ofReal_natCast, real_smul]
  exact smul_nonneg (by positivity)
    ((metric_reduces hd hm (inv_mul hM) m).mul_nonneg (Γ_nonneg m).nonneg
      (metric_nonneg hd hm m))

omit [Nonempty I] in
theorem density_low {H : Matrix (I × Words m I) B ℂ} {α : ℝ}
    (hH : low α (Γ I m) * H = H) (Q : CMatrix B) :
    low α (Γ I m) * density H Q * low α (Γ I m) = density H Q := by
  have h := congrArg Matrix.conjTranspose hH
  rw [conjTranspose_mul, low_adjoint] at h
  rw [density, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hH, Matrix.mul_assoc _ Hᴴ _, h]

omit [Nonempty I] in
theorem pair_low {H : Matrix (I × Words m I) B ℂ} {α : ℝ}
    (hH : low α (Γ I m) * H = H) (Q : CMatrix B) (T : CMatrix (I × Words m I)) :
    ((low α (Γ I m) * T * low α (Γ I m)) * density H Q).trace =
      (T * density H Q).trace := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (low _ _), Matrix.mul_assoc,
    density_low hH]

theorem erasure_sign {H : Matrix (I × Words m I) B ℂ} {α p : ℝ}
    (hH : low α (Γ I m) * H = H) (ha : 0 ≤ α) (hp : 0 < p)
    {M : CMatrix I} (hM : p • (1 : CMatrix I) ≤ M) {Q : CMatrix B} (hq : 0 ≤ Q) :
    signed H M Q ≤ (Fintype.card I : ℝ) * (α / p) * (reduction H (power m M) Q).trace.re := by
  have hm := (positive_definite hp hM).posSemidef.nonneg
  have hd : 0 ≤ (reduction H (∑ t : Fin m, site M 1 t) Q).trace.re :=
    reduction_nonneg H (Finset.sum_nonneg fun t _ => site_nonneg hm zero_le_one t) hq
  rw [signed_eq]
  refine (sub_le_self _ (div_nonneg hd (Nat.cast_nonneg _))).trans ?_
  have he := pair_mono (low_bell_bound hp ha hM m) (density_nonneg H hq)
  rw [pair_low hH, Matrix.smul_mul, real_trace_smul, ← trace_metric] at he
  exact he

theorem success_sign (H : Matrix (I × Words m I) B ℂ) {M : CMatrix I}
    (hM : (1/2 : ℝ) • (1 : CMatrix I) ≤ M) {Q : CMatrix B} (hq : 0 ≤ Q) :
    -((2 * m : ℝ) / Fintype.card I) * (reduction H (power m M) Q).trace.re ≤
      signed H M Q := by
  have hm := positive_definite (by norm_num) hM
  have hn := pair_nonneg (bellInsert_nonneg hm m) (density_nonneg H hq)
  have h₁ : (1 : CMatrix I) ≤ (2 : ℝ) • M := by
    have h := smul_le_smul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 2)
    simpa [smul_smul] using h
  have he := pair_mono (kron_mono_right (zero_le_one' (CMatrix I))
    (sum_site_le hm.posSemidef.nonneg h₁ m)) (density_nonneg H hq)
  rw [Matrix.kronecker_smul, Matrix.smul_mul, real_trace_smul, ← trace_metric,
    density, ← reduction_trace] at he
  rw [signed_eq]
  have h₂ := div_le_div_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith

end QuantumSwitch.Accuracy.Score
