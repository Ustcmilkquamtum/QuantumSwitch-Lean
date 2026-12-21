import Accuracy.Optimal.Shared.Calibration.Reflect
import Mathlib.Analysis.Convex.Jensen

/-! # Conjugation moments of a diagonal velocity with bounded trace -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Haar

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]

omit [DecidableEq T] in
theorem power_average (m : ℕ) (g : T → ℝ) :
    |(Fintype.card T:ℝ)⁻¹ * ∑ j, g j|^m ≤
      (Fintype.card T:ℝ)⁻¹ * ∑ j, |g j|^m := by
  have hw : ∑ _ : T, (Fintype.card T:ℝ)⁻¹ = 1 := by simp [Fintype.card_ne_zero]
  have h := (convexOn_pow m).map_sum_le
    (fun _ _ => by positivity) hw (p:=fun i => |g i|) (fun i _ => Set.mem_Ici.mpr (abs_nonneg (g i)))
  simp only [smul_eq_mul,← Finset.mul_sum] at h
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (Fintype.card T:ℝ)⁻¹ by positivity)]
  exact (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)) m).trans h

def center (f : T → ℂ) : CMatrix T :=
  ((Fintype.card T:ℂ)⁻¹ * ∑ j, f j) • (1 : CMatrix T)

theorem diagonal_average (f : T → ℂ) :
    Matrix.diagonal f = ((Fintype.card T:ℝ)⁻¹ • ∑ j, antisym f j) + center f := by
  ext i j
  rw [center,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.sum_apply]
  by_cases h : i = j
  · subst j
    simp only [antisym,Matrix.diagonal_apply_eq,Matrix.one_apply_eq,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,reflect_sum,
      Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul,mul_one]
    have hs : (Fintype.card T:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
    ring
  · simp [h,antisym]

theorem center_hs (f : T → ℂ) (hs : ‖∑ i, f i‖ ≤ 8) :
    Calibration.hs (center f) ^ 2 ≤ 64 / Fintype.card T := by
  have ht : 0 < (Fintype.card T:ℝ) := by positivity
  have he (c : ℂ) : Calibration.hs (c • (1 : CMatrix T)) ^ 2 =
      ‖c‖^2 * Fintype.card T := by
    rw [hs_sq,← hs_one (T:=T),hs_sq]
    exact Gaussian.lengthSq_smul c _
  rw [center,he,norm_mul,norm_inv,Complex.norm_natCast,mul_pow,inv_pow]
  have ha : ‖∑ i, f i‖^2 ≤ 64 := by nlinarith [norm_nonneg (∑ i, f i)]
  field_simp
  exact ha

theorem abs_add_power (a b : ℝ) (m : ℕ) :
    |a+b|^(2*m) ≤ 4^m * (|a|^(2*m) + |b|^(2*m)) := by
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) _).trans
    ((add_pow_le (abs_nonneg _) (abs_nonneg _) _).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem diagonal_moment (f : T → ℂ) (hf : ∀ i, ‖f i‖ ≤ 8) (ht : ‖∑ i, f i‖ ≤ 8)
    (L : CMatrix T →ₗ[ℝ] ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hl : ∀ A, |L A| ≤ B * hs A) {m : ℕ} (hm : 0 < m) :
    (∫ W : Frame T, |L (orbit W (Matrix.diagonal f))|^(2*m) ∂unitaryHaarMeasure) ≤
      (65536 * B^2*m / Fintype.card T)^m := by
  let C := 8192 * B^2*m / Fintype.card T
  let g := fun j (W : Frame T) => |L (orbit W (antisym f j))|^(2*m)
  have h₁ (W : Frame T) : |L (orbit W (center f))|^(2*m) ≤ C^m := by
    have hw : |L (orbit W (center f))| ≤ B * hs (center f) :=
      (hl _).trans (mul_le_mul_of_nonneg_left (unitary_hs W W _) hb)
    rw [pow_mul]
    apply pow_le_pow_left₀ (sq_nonneg _)
    refine (pow_le_pow_left₀ (abs_nonneg _) hw 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (center_hs f ht) (sq_nonneg _)).trans ?_
    have hme : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    unfold C
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hme (sq_nonneg B)]
  have h₂ (j : T) : (∫ W, g j W ∂unitaryHaarMeasure) ≤ C^m :=
    exchange_moment (plus_exchange f j) (antisym_norm f hf j) L hb hl hm
  have h₃ (j : T) : Integrable (g j) unitaryHaarMeasure :=
    haar_int ((L.continuous_of_finiteDimensional.comp (orbit_continuous _)).abs.pow _)
  let c := (Fintype.card T:ℝ)⁻¹
  have h₄ (W : Frame T) :
      |L (orbit W (Matrix.diagonal f))|^(2*m) ≤
        4^m * (c * (∑ j, g j W) + C^m) := by
    rw [diagonal_average,map_add,map_add,map_smul,map_smul,map_sum,map_sum,smul_eq_mul]
    exact (abs_add_power _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (power_average _ _) (h₁ W)) (by positivity))
  refine (integral_mono
    (haar_int ((L.continuous_of_finiteDimensional.comp (orbit_continuous _)).abs.pow _))
    ((((integrable_finsetSum _ fun j _ => h₃ j).const_mul c).add
      (integrable_const (C^m))).const_mul _) h₄).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add ((integrable_finsetSum Finset.univ fun j _ => h₃ j).const_mul c)
    (integrable_const _),integral_const_mul,integral_finsetSum _ fun j _ => h₃ j,
    integral_const,probReal_univ,one_smul]
  have h₅ : c * (∑ j, ∫ W, g j W ∂unitaryHaarMeasure) ≤ C^m := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h₂ j)
      (show 0 ≤ c by unfold c; positivity)).trans_eq ?_
    simp [c,Fintype.card_ne_zero]
  refine (mul_le_mul_of_nonneg_left (add_le_add_left h₅ _) (by positivity)).trans ?_
  have h₆ : 2 ≤ (2:ℝ)^m := le_self_pow₀ (by norm_num) hm.ne'
  have hc : 0 ≤ C := by unfold C; positivity
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₆ (pow_nonneg hc m))
    (by positivity)).trans_eq ?_
  rw [← mul_pow,← mul_pow]
  unfold C
  congr 1
  ring

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
