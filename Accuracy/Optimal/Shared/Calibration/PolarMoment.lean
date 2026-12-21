import Accuracy.Optimal.Shared.Calibration.LinearMoment

/-!
# Real-linear tests on Haar matrices

The Gaussian polar factor has mean at least half the square root of
the dimension. Jensen's inequality transfers every even moment.
-/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian Haar

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {B : ℝ}

theorem haar_int {f : Frame T → ℝ} (hf : Continuous f) : Integrable f unitaryHaarMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem even_average {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {m : ℕ} (hm : 0 < m) (hf : Integrable f μ)
    (hi : Integrable (fun x => |f x|^(2*m)) μ) :
    |∫ x, f x ∂μ|^(2*m) ≤ ∫ x, |f x|^(2*m) ∂μ := by
  have h := norm_integral_le_integral_norm f (μ:=μ)
  simp only [Real.norm_eq_abs] at h
  exact (pow_le_pow_left₀ (abs_nonneg _) h _).trans
    (mean_power_le (by omega : 0 < 2*m) hf.abs.aestronglyMeasurable
      (fun _ => abs_nonneg _) hi (fun _ => le_rfl))

theorem linear_polar (L : CMatrix T →ₗ[ℝ] ℝ) {α : ℝ}
    (he : meanRadius T T = (α:ℂ) • (1 : CMatrix T)) (ha : 0 ≤ α)
    {m : ℕ} (hm : 0 < m)
    (hi : Integrable (fun x : T × T → ℂ => |L (array x)|^(2*m)) (standard (T × T))) :
    α^(2*m) * (∫ U : Frame T, |L U.val|^(2*m) ∂unitaryHaarMeasure) ≤
      ∫ x : T × T → ℂ, |L (array x)|^(2*m) ∂standard (T × T) := by
  let ι := Function.Embedding.refl T
  have hp := polar_preserving ι
  have hj : Integrable (fun x => |L (array (polar ι x))|^(2*m)) _ :=
    hp.integrable_comp_of_integrable hi
  have hc : Continuous (fun U : Frame T => |L U.val|^(2*m)) :=
    (L.continuous_of_finiteDimensional.comp continuous_subtype_val).abs.pow _
  rw [← pull_integral hp hi.aestronglyMeasurable,integral_prod _ hj,← integral_const_mul]
  refine integral_mono_ae ((haar_int hc).const_mul _) hj.integral_prod_left ?_
  filter_upwards [hj.prod_right_ae] with U hu
  let F := fun x : T × T → ℂ => L (U.val * radiusMat x)
  have hf : Integrable F (standard (T × T)) :=
    L.toContinuousLinearMap.integrable_comp ((radius_integrable T T).const_mul _)
  have hv : (∫ x, F x ∂standard (T × T)) = α * L U.val := by
    have hx := L.toContinuousLinearMap.integral_comp_comm
      ((radius_integrable T T).const_mul U.val)
    rw [integral_const_mul_of_integrable (radius_integrable T T),
      show (∫ x, radiusMat x ∂standard (T × T)) = _ from he,Complex.coe_smul,
      Matrix.mul_smul,Matrix.mul_one,map_smul,smul_eq_mul] at hx
    exact hx
  have hq (x : T × T → ℂ) : L (array (polar ι (U,x))) = F x := by
    rw [polar,array_entries]
    rfl
  change Integrable (fun x => |L (array (polar ι (U,x)))|^(2*m)) _ at hu
  simp_rw [hq] at hu
  have h := even_average hm hf hu
  rw [hv,abs_mul,abs_of_nonneg ha,mul_pow] at h
  simpa only [hq] using h

theorem haar_linear (L : CMatrix T →ₗ[ℝ] ℝ) (hb : 0 ≤ B)
    (hl : ∀ A, |L A| ≤ B * hs A) {m : ℕ} (hm : 0 < m) :
    (∫ U : Frame T, |L U.val|^(2*m) ∂unitaryHaarMeasure) ≤
      (4 * B^2*m / Fintype.card T)^m := by
  obtain ⟨α,ha,hb',he⟩ := polar_mean T T
  have hT : 0 < (Fintype.card T:ℝ) := by positivity
  have hx : 1/2 ≤ α := by
    rw [show (Fintype.card T:ℝ) / (2*Fintype.card T) = 1/2 by field_simp] at hb'
    linarith
  have ha' : 0 < α := by linarith
  obtain ⟨hi,h⟩ := gaussian_linear L hb hl m
  apply le_of_mul_le_mul_left _ (show 0 < (Real.sqrt (Fintype.card T) * α)^(2*m)
    by positivity)
  refine ((linear_polar L he (by positivity) hm hi).trans h).trans ?_
  rw [pow_mul,mul_pow (Real.sqrt (Fintype.card T)),Real.sq_sqrt hT.le,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hq : 1 ≤ α^2 * 4 := by nlinarith
  calc
    B^2*m ≤ B^2*m*(α^2*4) := le_mul_of_one_le_right (by positivity) hq
    _ = _ := by field_simp

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
