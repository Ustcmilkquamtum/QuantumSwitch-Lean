import Accuracy.Optimal.Shared.Occupation

/-! # Initial and terminal comparisons for the memory potential -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young

variable {T : Type} [Fintype T] [DecidableEq T] {Q : CMatrix T} {n R : ℕ}

theorem damp_as_axis (w : T → ℂ) (η : ℝ) :
    damp w η = (1-η * lengthSq w) • axis w + (1 - axis w) := by
  rw [damp,ray_eq_axis,sub_smul,one_smul,smul_smul]
  abel

omit [DecidableEq T] in
theorem damp_scalar_lower {w : T → ℂ} (hw : lengthSq w ≤ 1)
    {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) {r R : ℕ} (hr : r ≤ R) :
    Real.exp (-2 * η * R) ≤ (1-η * lengthSq w)^r := by
  have hx : Real.exp (-2 * η) ≤ 1 - η * lengthSq w := by
    rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*η))
      (show 0 ≤ 1-η by linarith)
    have hh := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_of_le_one_right ha hw) 1) (Real.exp_pos (2*η)).le
    nlinarith [mul_nonneg ha (show 0 ≤ 1-2*η by linarith)]
  have hy := pow_le_pow_left₀ (Real.exp_pos _).le hx R
  rw [← Real.exp_nat_mul,mul_comm (R : ℝ)] at hy
  exact hy.trans (pow_le_pow_of_le_one ((Real.exp_pos _).le.trans hx)
    (sub_le_self _ (mul_nonneg ha (lengthSq_nonneg _))) hr)

theorem baseValue_lower (n : ℕ) (hr : 0 < R) (hq : IsStarProjection Q)
    {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    Real.exp (-2 * η * R) • retained n R Q ≤ baseValue n R Q w η := by
  let P := retained n R Q
  have hp : Pᴴ = P := (retained_proj _ _ hq).isSelfAdjoint
  have he : P * (∑ s : Finset (Fin n), occupation s (axis w)) * P = P := by
    rw [occupation_sum,Matrix.mul_one,(retained_proj _ _ hq).isIdempotentElem.eq]
  have hd : wordPower n (damp w η) =
      ∑ s : Finset (Fin n), (1 - η * lengthSq w)^s.card • occupation s (axis w) := by
    rw [damp_as_axis,wordPower_affine]; rfl
  change _ • P ≤ P * wordPower n (damp w η) * P
  calc
    _ = Real.exp (-2 * η * R) • (P * (∑ s : Finset (Fin n), occupation s (axis w)) * P) :=
      congrArg _ he.symm
    _ ≤ _ := by
      rw [hd,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum,Matrix.mul_sum,Matrix.sum_mul]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Matrix.mul_smul,Matrix.smul_mul]
      by_cases hs : s.card ≤ R
      · have hh := (occupation_proj s (axis_proj w)).nonneg.posSemidef.conjTranspose_mul_mul_same P
        rw [hp] at hh
        exact smul_le_smul_of_nonneg_right (damp_scalar_lower hw ha hb hs) hh.nonneg
      · have hz : occupation s (axis w) * P = 0 := by
          unfold P
          rw [← retained_rows n R Q,← Matrix.mul_assoc,occupation_cut_zero s (by omega) hr,
            Matrix.zero_mul]
        rw [Matrix.mul_assoc,hz,Matrix.mul_zero,smul_zero,smul_zero]

theorem retained_le_liveValue (n : ℕ) (hr : 0 < R) (hq : IsStarProjection Q)
    {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    retained n R Q ≤ liveValue n R Q w η := by
  unfold liveValue
  refine le_trans ?_ (smul_le_smul_of_nonneg_left (baseValue_lower n hr hq hw ha hb)
    (show 0 ≤ liveScale R Q w η from (Real.exp_pos _).le))
  rw [smul_smul,liveScale,← Real.exp_add]
  have he : 1 ≤ Real.exp
      (2 * η * R + 4 * η * R * lengthSq (Q *ᵥ w) + -2 * η * R) := by
    apply Real.one_le_exp
    linarith [mul_nonneg (show 0 ≤ 4 * η * R by positivity) (lengthSq_nonneg (Q *ᵥ w))]
  simpa only [one_smul] using smul_le_smul_of_nonneg_right he (retained_proj n R hq).nonneg

theorem rowCut_all (T : Type) [Fintype T] [DecidableEq T] {n h : ℕ}
    (hn : n ≤ h) : rowCut T n h = 1 := by
  apply mulVec_injective
  funext x
  rw [one_mulVec]
  apply rowCut_fixed_of_sym_zero
  intro s hs
  have he := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
  omega

omit [Fintype T] in
theorem wordPower_empty (A : CMatrix T) : wordPower 0 A = 1 := by
  ext i j
  simp [wordPower,Words.tensor_entry,Matrix.one_apply,Subsingleton.elim i j]

theorem retained_empty (R : ℕ) (Q : CMatrix T) : retained 0 R Q = 1 := by
  rw [retained,rowCut_all T (Nat.zero_le _),wordPower_empty,Matrix.one_mul]

theorem baseValue_empty (R : ℕ) (Q : CMatrix T) (w : T → ℂ) (η : ℝ) :
    baseValue 0 R Q w η = 1 := by
  rw [baseValue,retained_empty,wordPower_empty,Matrix.one_mul,Matrix.one_mul]

theorem liveValue_empty (R : ℕ) (hq : IsStarProjection Q)
    {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) :
    liveValue 0 R Q w η ≤ Real.exp (6 * η * R) • (1 : CMatrix (Words 0 T)) := by
  rw [liveValue,baseValue_empty]
  refine smul_le_smul_of_nonneg_right (Real.exp_le_exp.mpr ?_) zero_le_one
  linarith [mul_le_of_le_one_right (show 0 ≤ 4 * η * R by positivity)
    ((projection_le hq w).trans hw)]

end QuantumSwitch.Accuracy.Optimal.Shared
