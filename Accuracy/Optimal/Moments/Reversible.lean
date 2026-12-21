import Accuracy.Optimal.Moments.ProbeBounds
import Accuracy.Optimal.Moments.Instances

/-! # A two-sided class of matrix changes -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {k n : ℕ} {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {ℓ t B : ℝ}

def Admissible (ℓ : ℝ) (g : CMatrix (Data k)) : Prop :=
  Near ℓ g ∧ ∃ h : CMatrix (Data k), Near ℓ h ∧ h*g = 1

theorem Admissible.one (hl : 0 < ℓ) : Admissible ℓ (1 : CMatrix (Data k)) := by
  have h : Near ℓ (1 : CMatrix (Data k)) :=
    ⟨0,0,by simp,fun _ _ _ => rfl,by rw [norm_zero]; positivity,by rw [norm_zero]; positivity⟩
  exact ⟨h,1,h,one_mul _⟩

theorem Admissible.test [NeZero k] {D : CMatrix (Data k)} (h : Tested ℓ D) (hl : 1 ≤ ℓ) :
    Admissible ℓ D⁻¹ :=
  ⟨h.near_inv hl,D,h.near hl,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (h.pd hl).isUnit)⟩

theorem admit_scalar [NeZero k] (hl : 0 < ℓ) :
    Admissible ℓ (1+(1/ℓ^2) • (1 : CMatrix (Data k))) := by
  have hn (x : ℝ) (hx : |x| ≤ 1/ℓ^2) : Near ℓ (1+x • (1 : CMatrix (Data k))) := by
    exact ⟨0,x • (1 : CMatrix (Data k)),by simp,fun _ _ _ => rfl,by rw [norm_zero]; positivity,
      by rw [norm_smul,norm_one,mul_one,Real.norm_eq_abs]; exact hx⟩
  refine ⟨hn _ (by rw [abs_of_pos (by positivity)]),_,hn (-(1/(1+ℓ^2))) ?_,?_⟩
  · rw [abs_neg,abs_of_pos (by positivity)]
    gcongr
    linarith
  rw [add_mul,one_mul,mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,one_mul,
    smul_smul,add_assoc,← add_smul,← add_smul,
    show 1/ℓ^2 + (-(1/(1+ℓ^2)) + -(1/(1+ℓ^2))*(1/ℓ^2)) = 0 by field_simp; ring,
    zero_smul,add_zero]

theorem admit_shear [NeZero k] (hl : 0 < ℓ) {c e : Bit} (hne : c ≠ e)
    (A : CMatrix (Fin k)) {z : ℂ} (hz : ℓ^2 * (‖z‖ * ‖A‖)^2 ≤ 1) :
    Admissible ℓ ((1+z • off c e A)ᴴ * (1+z • off c e A)) := by
  let B := z • off c e A
  have hn : ‖B‖ ≤ 1/ℓ := by
    unfold B
    rw [norm_smul]
    apply (mul_le_mul_of_nonneg_left (off_norm c e A) (norm_nonneg z)).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,one_pow,le_div_iff₀ (by positivity),mul_comm]
    exact hz
  have hb : Cross B := Cross.smul (off_zero c e hne A) _
  have h : (1 + -B) * (1+B) = 1 := by
    have he : B*B = 0 := by
      simp [B,off_sq c e hne]
    rw [add_mul,one_mul,neg_mul,mul_add,mul_one,he,add_zero,add_neg_cancel_right]
  refine ⟨?_,_,Near.product (show Cross (-B) by intro i j hij; simp [hb i j hij])
    hl (by rwa [norm_neg]),?_⟩
  · have hh := Near.product hb.adj hl (by rwa [Matrix.l2_opNorm_conjTranspose])
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose] at hh
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one]
    exact hh
  have he : (1 + -B)ᴴ * (1+B)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul,mul_eq_one_comm.mp h,Matrix.conjTranspose_one]
  change (1 + -B) * (1 + -B)ᴴ * ((1+B)ᴴ * (1+B)) = 1
  rw [mul_assoc,← mul_assoc (1 + -B)ᴴ,he,one_mul,h]

end QuantumSwitch.Accuracy.Optimal.Moments
