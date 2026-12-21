import Accuracy.Optimal.Shared.Calibration.Flow

/-! # Integration of a differentiable test along the conjugated path -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Haar

attribute [local instance] Measure.Subtype.measureSpace

abbrev Time := Set.Icc (0:ℝ) 1

theorem time_probability : IsProbabilityMeasure (volume : Measure Time) := by
  constructor
  change (volume.comap ((↑) : Time → ℝ)) Set.univ = 1
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  rw [Set.image_univ,Subtype.range_coe]
  simp

variable {T : Type} [Fintype T] [DecidableEq T] {f : CMatrix T → ℝ}

def slope (f : CMatrix T → ℝ) (V : Frame T) : CMatrix T →ₗ[ℝ] ℝ where
  toFun A := fderiv ℝ f V.val (V.val * A)
  map_add' _ _ := by rw [Matrix.mul_add,map_add]
  map_smul' _ _ := by rw [Matrix.mul_smul,map_smul]; rfl

theorem slope_bound [Nonempty T] {B : ℝ} (hb : 0 ≤ B)
    (hl : ∀ (V : Frame T) A, |fderiv ℝ f V.val A| ≤ B * hs A) (V : Frame T)
    (A : CMatrix T) : |slope f V A| ≤ B * hs A := by
  refine (hl V _).trans (mul_le_mul_of_nonneg_left ((hs_mul_left _ _).trans_eq ?_) hb)
  rw [CStarRing.norm_of_mem_unitary V.property,one_mul]

theorem slope_continuous (hf : ContDiff ℝ 1 f) (φ : T → ℝ) :
    Continuous (fun z : Pairs T => slope f z.1 (velocity φ z.2)) := by
  have hv : Continuous (fun W : Frame T => velocity φ W) := orbit_continuous _
  have hu : Continuous (fun z : Pairs T => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact ((hf.continuous_fderiv (by simp)).comp hu).clm_apply
    (hu.matrix_mul (hv.comp continuous_snd))

def changeRate (f : CMatrix T → ℝ) (φ : T → ℝ) (p : Pairs T) (t : ℝ) :=
  slope f (p.1 * arc φ p.2 t) (velocity φ p.2)

theorem rate_continuous (hf : ContDiff ℝ 1 f) (φ : T → ℝ) :
    Continuous (fun z : Pairs T × ℝ => changeRate f φ z.1 z.2) :=
  (slope_continuous hf φ).comp ((continuous_fst.fst.mul
    ((arc_continuous φ).comp (continuous_fst.snd.prodMk continuous_snd))).prodMk
    continuous_fst.snd)

theorem arc_integral (hf : ContDiff ℝ 1 f) (φ : T → ℝ) (p : Pairs T) :
    (∫ t : Time, changeRate f φ p t) = f (p.1 * arc φ p.2 1).val - f p.1.val := by
  rw [integral_subtype measurableSet_Icc (changeRate f φ p),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hd (t : ℝ) :
      HasDerivAt (fun t => f (p.1 * arc φ p.2 t).val) (changeRate f φ p t) t :=
    ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (arc_derivative _ _ _ _))
  have hc : Continuous (changeRate f φ p) :=
    (rate_continuous hf φ).comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _),arc_zero,mul_one]

theorem arc_power (hf : ContDiff ℝ 1 f) (φ : T → ℝ) (p : Pairs T) {m : ℕ} (hm : 0 < m) :
    |f (p.1 * arc φ p.2 1).val - f p.1.val|^(2*m) ≤
      ∫ t : Time, |changeRate f φ p t|^(2*m) := by
  let _ := time_probability
  have hc : Continuous (fun t : Time => changeRate f φ p t) :=
    (rate_continuous hf φ).comp (continuous_const.prodMk continuous_subtype_val)
  rw [← arc_integral hf]
  exact even_average hm
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hc.abs.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
