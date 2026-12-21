import Accuracy.Optimal.Shared.Damping

/-! # The weighted coherent measurement before angular normalization -/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def tiltRate (w : T → ℂ) (η : ℝ) : ℝ := η / (1 - η * lengthSq w)

omit [DecidableEq T] in
theorem tiltRate_range {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η)
    (hb : η ≤ 1/4) : 0 ≤ tiltRate w η ∧ tiltRate w η ≤ 4*η/3 := by
  have h : 3/4 ≤ 1 - η * lengthSq w := by linarith [mul_le_of_le_one_right ha hw]
  unfold tiltRate
  exact ⟨div_nonneg ha (by linarith),(div_le_iff₀ (by linarith : 0 < 1 - η * lengthSq w)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left h ha])⟩

omit [DecidableEq T] in
theorem ray_mulVec (A : CMatrix T) (x : T → ℂ) :
    ray (A *ᵥ x) = A * ray x * Aᴴ := by
  rw [ray,ray,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,star_mulVec]

omit [DecidableEq T] in
theorem form_pullback (A B : CMatrix T) (x : T → ℂ) :
    star (A *ᵥ x) ⬝ᵥ B *ᵥ (A *ᵥ x) = star x ⬝ᵥ (Aᴴ * B * A) *ᵥ x := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]

theorem damp_root_score {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η)
    (hb : η < 1) (x : T → ℂ) :
    let G := CFC.sqrt (damp w η); -(tiltRate w η) * ‖star w ⬝ᵥ (G *ᵥ x)‖^2 = lengthSq (G *ᵥ x) - lengthSq x := by
  intro G
  have hp := (damp_posDef hw ha hb).posSemidef.nonneg
  have hg : Gᴴ = G := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have hs : G * G = damp w η := CFC.sqrt_mul_sqrt_self _ hp
  have hc : Commute G (ray w) := (damp_ray_commute w η).cfcₙ_nnreal NNReal.sqrt
  have he : Gᴴ * ray w * G = (1 - η * lengthSq w) • ray w := by
    rw [hg,Matrix.mul_assoc,← hc.eq,← Matrix.mul_assoc,hs,damp_ray]
  have hd : 0 < 1 - η * lengthSq w :=
    sub_pos.mpr ((mul_le_of_le_one_right ha hw).trans_lt hb)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_neg,← ray_form,form_pullback,he,smul_mulVec,
    dotProduct_smul,Complex.real_smul,Complex.ofReal_sub (lengthSq (G *ᵥ x)) (lengthSq x),lengthSq_inner,lengthSq_inner,
    star_mulVec,← dotProduct_mulVec,mulVec_mulVec,hg,hs,damp,sub_mulVec,one_mulVec,
    smul_mulVec,dotProduct_sub,dotProduct_smul,Complex.real_smul]
  rw [← mul_assoc,neg_mul,← Complex.ofReal_mul,tiltRate,div_mul_cancel₀ _ hd.ne']
  ring

theorem damp_root_det {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η)
    (hb : η < 1) :
    ‖(CFC.sqrt (damp w η)).det‖^2 = 1 - η * lengthSq w := by
  have hs := CFC.sqrt_mul_sqrt_self _ (damp_posDef hw ha hb).posSemidef.nonneg
  rw [sq,← norm_mul,← Matrix.det_mul,hs,damp_det,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr ((mul_le_of_le_one_right ha hw).trans_lt hb))]

def dampScore (w : T → ℂ) (η : ℝ) (x : T → ℂ) :=
  -tiltRate w η * ‖star w ⬝ᵥ x‖^2

theorem damp_ray_change {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η)
    (hb : η < 1) (s : Finset (Fin n)) :
    let G := masked s (CFC.sqrt (damp w η))
    intMat (standard T) (fun x => Real.exp (dampScore w η x) • masked s (ray x)) ∧
    meanMat (standard T) (fun x => Real.exp (dampScore w η x) • masked s (ray x)) =
      (1 - η * lengthSq w) • (G * meanMat (standard T) (fun x => masked s (ray x)) * Gᴴ) := by
  intro G
  let A := CFC.sqrt (damp w η)
  have hx : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    ((CFC.isUnit_sqrt_iff _ (damp_posDef hw ha hb).posSemidef.nonneg).mpr (damp_posDef hw ha hb).isUnit)
  have he (x : T → ℂ) : masked s (ray (A *ᵥ x)) = G * masked s (ray x) * Gᴴ := by
    unfold G
    rw [ray_mulVec,masked_adjoint,masked_mul,masked_mul]
  have hchange (u v : Words n T) := gaussian_change hx (p := dampScore w η)
    (damp_root_score hw ha hb) (fun x => masked s (ray x) u v)
  constructor
  · intro u v
    simp only [Matrix.smul_apply]
    apply (hchange u v).1.mpr
    simp_rw [he]
    exact (((masked_ray_int s).left G).right Gᴴ) u v
  · rw [← meanMat_left (masked_ray_int s) G,← meanMat_right ((masked_ray_int s).left G) Gᴴ]
    ext u v
    have hg := (hchange u v).2
    simp_rw [he] at hg
    simp only [meanMat_apply,Matrix.smul_apply]
    rw [← damp_root_det hw ha hb]
    exact hg

end QuantumSwitch.Accuracy.Optimal.Shared
