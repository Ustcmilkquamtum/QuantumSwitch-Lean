import Accuracy.Optimal.Shared.SphereRule
import Accuracy.Optimal.Shared.DampChange

/-!
# Domination for a finite negative occupation test

The radial integral provides the exact scalar needed by the common
quadrature. The finite outcome set is independent of the measured
direction w and the tilt size η.
-/

open Matrix MeasureTheory QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Haar Gaussian Young

section Order

variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype E] [DecidableEq E]

theorem meanMat_mono {A B : Ω → CMatrix E} (ha : intMat μ A) (hb : intMat μ B)
    (hle : ∀ x, A x ≤ B x) : meanMat μ A ≤ meanMat μ B := by
  rw [← sub_nonneg]
  have h : meanMat μ B - meanMat μ A = meanMat μ (fun x => B x - A x) := by
    ext i j
    rw [Matrix.sub_apply,meanMat_apply,meanMat_apply,meanMat_apply]
    exact (integral_sub (hb i j) (ha i j)).symm
  rw [h]
  exact meanMat_nonneg (fun i j => (hb i j).sub (ha i j)) (fun x => sub_nonneg.mpr (hle x))

omit [Fintype E] [DecidableEq E] in
theorem meanMat_smul (t : ℝ) (A : Ω → CMatrix E) :
    meanMat μ (fun x => t • A x) = t • meanMat μ A := by
  ext i j
  simp only [meanMat_apply,Matrix.smul_apply,integral_smul]

end Order

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

theorem masked_pos (s : Finset (Fin n)) {A : CMatrix T} (ha : 0 ≤ A) :
    0 ≤ masked s A := by
  have hh := Matrix.posSemidef_conjTranspose_mul_self (masked s (CFC.sqrt A))
  rw [masked_adjoint,(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq,masked_mul,
    CFC.sqrt_mul_sqrt_self _ ha] at hh
  exact hh.nonneg

omit [DecidableEq T] in
theorem angularPenalty_lower {w v : T → ℂ} (hw : lengthSq w ≤ 1) (hv : lengthSq v = 1)
    {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) (r : ℕ) :
    Real.exp (-4 * η * r * ‖star w ⬝ᵥ v‖^2) ≤ angularPenalty (3*r) η w v := by
  let y := η * ‖star w ⬝ᵥ v‖^2
  have hy : 0 ≤ y := by unfold y; positivity
  have hu : y ≤ 1/4 := by
    have ht := lengthSq_dot (star w) v
    rw [star_length,hv,mul_one] at ht
    exact (mul_le_of_le_one_right ha (ht.trans hw)).trans hb
  have hx : Real.exp (-4*y/3) ≤ 1-y := by
    rw [neg_mul,neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (4*y/3))
      (show 0 ≤ 1-y by linarith)
    nlinarith [mul_nonneg hy (show 0 ≤ 1-4*y by linarith)]
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le hx (3*r)
  rw [← Real.exp_nat_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  congr 1
  unfold y
  push_cast
  ring

omit [DecidableEq T] in
theorem angularPenalty_upper {w v : T → ℂ} (hw : lengthSq w ≤ 1) (hv : lengthSq v = 1)
    {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) (r : ℕ) (hr : Fintype.card T ≤ r) :
    angularPenalty (3*r) η w v ≤
      Real.exp (-(tiltRate w η * ‖star w ⬝ᵥ v‖^2) * (Fintype.card T + (r : ℝ))) := by
  let y := ‖star w ⬝ᵥ v‖^2
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 1 := by
    have ht := lengthSq_dot (star w) v
    rw [star_length,hv,mul_one] at ht
    exact ht.trans hw
  have hx : 0 ≤ 1-η*y := by linarith [mul_le_of_le_one_right ha hy']
  have hh := pow_le_pow_left₀ hx (show 1-η*y ≤ Real.exp (-(η*y))
    from by linarith [Real.add_one_le_exp (-(η*y))]) (3*r)
  rw [← Real.exp_nat_mul] at hh
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  have hu := (tiltRate_range hw ha hb).2
  have hr' : (Fintype.card T : ℝ) ≤ r := by exact_mod_cast hr
  have hl : tiltRate w η * (Fintype.card T + (r : ℝ)) ≤ η * (3*(r : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
    nlinarith
  push_cast
  change 3 * (r : ℝ) * -(η * y) ≤ -(tiltRate w η * y) * (Fintype.card T + (r : ℝ))
  linarith [mul_le_mul_of_nonneg_right hl hy]

end QuantumSwitch.Accuracy.Optimal.Shared
