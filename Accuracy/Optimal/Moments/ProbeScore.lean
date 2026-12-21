import Accuracy.Optimal.Moments.Tests

/-! # Recovering a real matrix element from two Laplace tests -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Gaussian Lower Lower.Frame Shared
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate MatrixOrder ComplexOrder

variable {k : ℕ}

abbrev Sample (k : ℕ) := Data k × Data k → ℂ

def den (ℓ : ℝ) (a b : Bit) : ℝ := if a = b then ℓ^2 else ℓ

def Tested (ℓ : ℝ) (D : CMatrix (Data k)) : Prop :=
  (∃ u : Axes k, ∃ c, D = u.radial c (-(1/(2*ℓ^2)))) ∨
  (∃ u : Axes k, ∃ c e, c ≠ e ∧ D = u.tilt c e (-(1/ℓ)))

namespace Axes

variable (u : Axes k) (x : Sample k) (c e : Bit)

def moment := (overlap (u.dir c) (portion (collectiveK x) c e *ᵥ u.dir e)).re

theorem moment_inner :
    u.moment x c e = (⟪WithLp.toLp 2 (u.dir c),
      action (portion (collectiveK x) c e) (WithLp.toLp 2 (u.dir e))⟫_ℂ).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,action_apply,dotProduct_comm]
  rfl

theorem moment_symm : u.moment x c e = u.moment x e c := by
  have hh : (portion (collectiveK x) c e)ᴴ = portion (collectiveK x) e c := by
    simp [portion,Matrix.mul_assoc,(collectiveK_pos x).posSemidef.isHermitian.eq]
  rw [moment,moment,adjoint_pair,hh,overlap_flip,Complex.conj_re]

theorem radial_score (t : ℝ) :
    tiltScore (u.radial c (-t)) x = t * u.moment x c c := by
  rw [tiltScore,radial,neg_smul,← sub_eq_add_neg,sub_sub_cancel,Matrix.smul_mul,
    Matrix.trace_smul,trace_line,Complex.real_smul,Complex.re_ofReal_mul,moment]

theorem cross_score (t : ℝ) :
    tiltScore (u.tilt c e (-t)) x = 2*t*u.moment x c e - t^2*u.moment x c c := by
  rw [tiltScore,tilt_expand,show ∀ A : CMatrix (Data k), 1-(1+A) = -A by intro; abel]
  simp only [Matrix.neg_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_neg,Matrix.trace_add,
    Matrix.trace_smul,trace_line,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.neg_re,Complex.add_re]
  change -(-t*u.moment x e c + -t*u.moment x c e + (-t)^2*u.moment x c c) = _
  rw [u.moment_symm x e c]
  ring

variable {ℓ b : ℝ}

theorem diagonal_test (hl : 0 < ℓ)
    (h : tiltScore (u.radial c (-(1/(2*ℓ^2)))) x ≤ b) :
    u.moment x c c ≤ 2*b*ℓ^2 := by
  rw [radial_score,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)] at h
  linarith

theorem cross_test (hl : 0 < ℓ) (hb : 0 ≤ b)
    (hd : tiltScore (u.radial c (-(1/(2*ℓ^2)))) x ≤ b)
    (h : tiltScore (u.tilt c e (-(1/ℓ))) x ≤ b) :
    u.moment x c e ≤ 2*b*ℓ := by
  have he := u.diagonal_test x c hl hd
  rw [cross_score] at h
  field_simp at h
  apply le_of_mul_le_mul_left _ hl
  linarith only [he,h,mul_nonneg hb (sq_nonneg ℓ)]

end Axes
end QuantumSwitch.Accuracy.Optimal.Moments
