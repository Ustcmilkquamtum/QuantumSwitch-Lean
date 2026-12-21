import Accuracy.Optimal.Shared.Calibration.SpinBound

/-! # Conjugation moments via the larger subspace -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Haar Precision

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {P X : CMatrix T}

theorem shifted_average {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {f : Frame T → ℝ} (hf : Continuous f) (U : Frame D → Frame T) (hu : Continuous U)
    {a : ℝ} (ha : ∀ W : Frame T, (∫ V : Frame D, f (W * U V) ∂unitaryHaarMeasure) ≤ a) :
    (∫ W : Frame T, f W ∂unitaryHaarMeasure) ≤ a := by
  let _ := haar_right_inv (E:=T)
  have hc : Continuous (fun z : Frame T × Frame D => f (z.1 * U z.2)) :=
    hf.comp (continuous_fst.mul (hu.comp continuous_snd))
  have hi : Integrable (fun z : Frame T × Frame D => f (z.1 * U z.2))
      (unitaryHaarMeasure.prod unitaryHaarMeasure) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono hi.integral_prod_left (integrable_const a) ha
  rw [← integral_prod _ hi,integral_prod_symm _ hi] at h
  simpa only [integral_mul_right_eq_self,integral_const,probReal_univ,one_smul] using h

omit [Nonempty T] in
theorem Part.rotate_continuous (V : Carrier P) (hp : IsStarProjection P) :
    Continuous (rotate V hp) := by
  apply Continuous.subtype_mk
  unfold put
  fun_prop

theorem exchange_moment (h : Exchanges P X) (hx : ‖X‖ ≤ 16)
    (L : CMatrix T →ₗ[ℝ] ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hl : ∀ A, |L A| ≤ B * hs A) {m : ℕ} (hm : 0 < m) :
    (∫ W : Frame T, |L (orbit W X)|^(2*m) ∂unitaryHaarMeasure) ≤
      (8192 * B^2*m / Fintype.card T)^m := by
  obtain ⟨Q,hq,hr⟩ := h.large
  let V := Carrier.ofProjection hq.proj
  rw [rank_of_isometry V.iso V.image] at hr
  have ht := Fintype.card_pos (α:=T)
  have hn : Nonempty V.space := Fintype.card_pos_iff.mp (by omega)
  refine shifted_average (f:=fun W => |L (orbit W X)|^(2*m)) ((L.continuous_of_finiteDimensional.comp
    (orbit_continuous X)).abs.pow _) _ (Part.rotate_continuous V hq.proj) ?_
  intro W
  let F := L.comp ((orbit W).comp (Part.spin V X))
  have hf (Y : CMatrix V.space) : |F Y| ≤ 32 * B * hs Y := by
    refine (hl _).trans ((mul_le_mul_of_nonneg_left
      ((unitary_hs W W _).trans (Part.spin_hs V hq.proj X Y)) hb).trans ?_)
    have hy := hs_nonneg Y
    nlinarith [mul_le_mul_of_nonneg_right hx (mul_nonneg hb hy)]
  have he (U : Frame V.space) : L (orbit (W * Part.rotate V hq.proj U) X) = F U.val := by
    rw [orbit_mul,orbit_apply (Part.rotate V hq.proj U),Part.rotate_conjugate V hq]
    rfl
  simp_rw [he]
  refine (haar_linear F (by positivity) hf hm).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : (Fintype.card T:ℝ) ≤ 2 * Fintype.card V.space := by exact_mod_cast hr
  nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ B^2*m by positivity)]

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
