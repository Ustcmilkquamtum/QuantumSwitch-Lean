import Accuracy.Optimal.Shared.Penalty

/-! # Integrating out the radius in the retiring instrument -/

open Matrix MeasureTheory QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Haar Gaussian Young

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def radialFactor (r : ℕ) (w v : T → ℂ) (η : ℝ) : ℝ :=
  ∫ x, Real.exp (-(tiltRate w η * ‖star w ⬝ᵥ v‖^2) * lengthSq x) * lengthSq x^r ∂standard T

omit [DecidableEq T] in
theorem radialFactor_bound {w v : T → ℂ} (hw : lengthSq w ≤ 1) (hv : lengthSq v = 1)
    {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) (r : ℕ) (hr : Fintype.card T ≤ r) :
    ((Fintype.card T).ascFactorial r : ℝ) * angularPenalty (3*r) η w v ≤
      radialFactor r w v η := by
  have hp := (tiltRate_range hw ha hb).1
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (angularPenalty_upper hw hv ha hb r hr)
    (by positivity)).trans (negative_tilt_lower T r (mul_nonneg hp (sq_nonneg _)))

theorem dampScore_polar (i : T) (w : T → ℂ) (η : ℝ) (U : Frame T) (x : T → ℂ) :
    dampScore w η (vectorPolar i (U,x)) =
      -(tiltRate w η * ‖star w ⬝ᵥ direction i U‖^2) * lengthSq x := by
  rw [dampScore,vectorPolar,dotProduct_smul,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,Real.sq_sqrt (lengthSq_nonneg x)]
  ring

theorem inner_radial_integral (i : T) (w : T → ℂ) (η : ℝ) (s : Finset (Fin n))
    (u v : Words n T) (U : Frame T) :
    (∫ x, (Real.exp (dampScore w η (vectorPolar i (U,x))) •
      masked s (ray (vectorPolar i (U,x)))) u v ∂standard T) =
        radialFactor s.card w (direction i U) η • masked s (ray (direction i U)) u v := by
  simp only [masked_polar,dampScore_polar,Matrix.smul_apply,smul_smul,integral_smul_const]
  rfl

variable [Nonempty T]

theorem masked_radial_integral (s : Finset (Fin n)) (i : T) {w : T → ℂ}
    (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η < 1) :
    let F := fun U => radialFactor s.card w (direction i U) η • masked s (ray (direction i U))
    intMat unitaryHaarMeasure F ∧
      meanMat unitaryHaarMeasure F =
        meanMat (standard T) (fun x => Real.exp (dampScore w η x) • masked s (ray x)) := by
  intro F
  let H := fun x => Real.exp (dampScore w η x) • masked s (ray x)
  have hi := (damp_ray_change hw ha hb s).1
  have hm := vectorPolar_preserving i
  have hp (u v : Words n T) :
      Integrable (fun z => H (vectorPolar i z) u v)
        ((unitaryHaarMeasure (a := T)).prod (standard T)) :=
    hm.integrable_comp_of_integrable (hi u v)
  have he (u v : Words n T) (U : Frame T) :
      (∫ x, H (vectorPolar i (U,x)) u v ∂standard T) = F U u v :=
    inner_radial_integral i w η s u v U
  constructor
  · intro u v
    have ht := (hp u v).integral_prod_left
    simp_rw [he u v] at ht
    exact ht
  · ext u v
    change (∫ U, F U u v ∂unitaryHaarMeasure) = ∫ x, H x u v ∂standard T
    simp_rw [← he u v]
    rw [← integral_prod _ (hp u v)]
    exact pull_integral hm (hi u v).aestronglyMeasurable

theorem sphere_penalty_int (s : Finset (Fin n)) (r : ℕ) (i : T) (w : T → ℂ) (η : ℝ) :
    intMat unitaryHaarMeasure (fun U =>
      angularPenalty r η w (direction i U) • masked s (ray (direction i U))) := by
  intro u v
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  simp only [Matrix.smul_apply,masked_ray_entry,angularPenalty,dotProduct]
  fun_prop

theorem sphere_negative (s : Finset (Fin n)) (i : T) {w : T → ℂ}
    (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4)
    (hr : Fintype.card T ≤ s.card) :
    let M := fun U =>
      angularPenalty (3*s.card) η w (direction i U) • masked s (ray (direction i U))
    let G := masked s (CFC.sqrt (damp w η))
    meanMat unitaryHaarMeasure M ≤
      G * meanMat unitaryHaarMeasure (fun U => masked s (ray (direction i U))) * Gᴴ := by
  intro M G
  let m : ℝ := (Fintype.card T).ascFactorial s.card
  have hm : 0 < m := radial_moment_pos T _
  have hb' : η < 1 := by linarith
  obtain ⟨hi,he⟩ := masked_radial_integral s i hw ha hb'
  have hle : m • meanMat unitaryHaarMeasure M ≤
      meanMat (standard T) (fun x => Real.exp (dampScore w η x) • masked s (ray x)) := by
    rw [← meanMat_smul,← he]
    apply meanMat_mono _ hi
    · intro U
      unfold M
      rw [smul_smul]
      exact smul_le_smul_of_nonneg_right
        (radialFactor_bound hw (direction_unit i U) ha hb _ hr) (masked_pos s (ray_nonneg _))
    · intro u v
      simp only [Matrix.smul_apply]
      exact ((sphere_penalty_int s (3*s.card) i w η) u v).smul m
  have he' : meanMat (standard T) (fun x => masked s (ray x)) =
      m • meanMat unitaryHaarMeasure (fun U => masked s (ray (direction i U))) := by
    ext u v
    exact direction_integral i s u v
  rw [(damp_ray_change hw ha hb' s).2,he',Matrix.mul_smul,Matrix.smul_mul] at hle
  have hpos := (meanMat_nonneg (masked_direction_int i s)
    (fun U => masked_pos s (ray_nonneg _))).posSemidef.mul_mul_conjTranspose_same G
  have ht := hle.trans (smul_le_smul_of_nonneg_right
    (show 1 - η * lengthSq w ≤ 1 from sub_le_self _ (mul_nonneg ha (lengthSq_nonneg _)))
    (smul_nonneg hm.le hpos.nonneg))
  rw [one_smul] at ht
  exact le_of_smul_le_smul_left ht hm

end QuantumSwitch.Accuracy.Optimal.Shared
