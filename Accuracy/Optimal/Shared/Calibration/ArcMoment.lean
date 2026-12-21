import Accuracy.Optimal.Shared.Calibration.ArcIntegral

/-! # Interchanging the time, position and velocity averages -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Haar
attribute [local instance] Measure.Subtype.measureSpace

theorem product_average {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X × Y → ℝ} (hi : Integrable f (μ.prod ν)) {B : ℝ}
    (hb : ∀ x, (∫ y, f (x,y) ∂ν) ≤ B) : (∫ z, f z ∂μ.prod ν) ≤ B := by
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (integrable_const B) hb).trans_eq ?_
  simp

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {f : CMatrix T → ℝ} {B : ℝ} {m : ℕ}

theorem change_coordinate (g : Pairs T → ℝ) (hg : Continuous g)
    (R : Frame T → Frame T) (hr : Continuous R) :
    (∫ p : Pairs T, g (p.1 * R p.2,p.2) ∂law T) = ∫ p, g p ∂law T := by
  let _ := haar_right_inv (E:=T)
  have h₁ : Integrable (fun p : Pairs T => g (p.1 * R p.2,p.2)) (law T) :=
    (hg.comp ((continuous_fst.mul (hr.comp continuous_snd)).prodMk continuous_snd)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable g (law T) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod_symm _ h₁,integral_prod_symm _ h₂]
  exact integral_congr_ae (Filter.Eventually.of_forall fun W =>
    integral_mul_right_eq_self (μ:=unitaryHaarMeasure) (fun U => g (U,W)) (R W))

theorem rate_moment (hf : ContDiff ℝ 1 f) (hb : 0 ≤ B)
    (hl : ∀ (V : Frame T) A, |fderiv ℝ f V.val A| ≤ B * hs A)
    (φ : T → ℝ) (hp : ∀ i, |φ i| ≤ 8) (hq : |∑ i, φ i| ≤ 8)
    (hm : 0 < m) (t : ℝ) :
    (∫ p : Pairs T, |changeRate f φ p t|^(2*m) ∂law T) ≤
      (65536 * B^2*m / Fintype.card T)^m := by
  let g := fun p : Pairs T => |slope f p.1 (velocity φ p.2)|^(2*m)
  have hg : Continuous g := (slope_continuous hf φ).abs.pow _
  have hr : Continuous (fun W => arc φ W t) :=
    (arc_continuous φ).comp (continuous_id.prodMk continuous_const)
  refine (change_coordinate g hg _ hr).trans_le ?_
  refine product_average (hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ?_
  exact fun U => velocity_moment φ hp hq (slope f U) hb (slope_bound hb hl U) hm

theorem fixed_path_moment (hf : ContDiff ℝ 1 f) (hb : 0 ≤ B)
    (hl : ∀ (V : Frame T) A, |fderiv ℝ f V.val A| ≤ B * hs A)
    (φ : T → ℝ) (hp : ∀ i, |φ i| ≤ 8) (hq : |∑ i, φ i| ≤ 8)
    (hm : 0 < m) :
    (∫ p : Pairs T, |f (p.1 * arc φ p.2 1).val - f p.1.val|^(2*m) ∂law T) ≤
      (65536 * B^2*m / Fintype.card T)^m := by
  let _ := time_probability
  let g := fun z : Time × Pairs T => |changeRate f φ z.2 z.1|^(2*m)
  have hc : Continuous g :=
    ((rate_continuous hf φ).comp (continuous_snd.prodMk
      (continuous_subtype_val.comp continuous_fst))).abs.pow _
  have hi : Integrable g (volume.prod (law T)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr : Continuous (fun W => arc φ W 1) :=
    (arc_continuous φ).comp (continuous_id.prodMk continuous_const)
  have hj : Continuous (fun p : Pairs T =>
      |f (p.1 * arc φ p.2 1).val - f p.1.val|^(2*m)) := by
    have hfc := hf.continuous.comp (continuous_subtype_val (p:=fun M : CMatrix T => M ∈ unitary (CMatrix T)))
    exact ((hfc.comp (continuous_fst.mul (hr.comp continuous_snd))).sub
      (hfc.comp continuous_fst)).abs.pow _
  refine le_trans ?_ (product_average hi fun t => rate_moment hf hb hl φ hp hq hm t)
  rw [integral_prod_symm _ hi]
  exact integral_mono (hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hi.integral_prod_right (fun p => arc_power hf φ p hm)

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
