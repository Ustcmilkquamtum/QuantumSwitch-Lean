import Accuracy.Optimal.Moments.Plane

/-!
# Rank-one and rank-two perturbations

Cross tests use an elementary shear and its adjoint. Their determinant
is exactly one, including before compression to a tensor degree.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments.Axes

open QIT Matrix Lower Lower.Frame Shared
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {k : ℕ} (u : Axes k) (a b : Bit) (r : ℝ)

def radial : CMatrix (Data k) := 1 + r • u.line a a

def shift : CMatrix (Data k) := 1 + r • u.line a b

def tilt : CMatrix (Data k) := u.shift a b r * u.shift b a r

@[simp] theorem radial_adj : (u.radial a r)ᴴ = u.radial a r := by simp [radial]
@[simp] theorem shift_adj : (u.shift a b r)ᴴ = u.shift b a r := by simp [shift]
@[simp] theorem tilt_adj : (u.tilt a b r)ᴴ = u.tilt a b r := by simp [tilt]

theorem radial_mul (t : ℝ) :
    u.radial a r * u.radial a t = u.radial a (r + t + r*t) := by
  simp only [radial,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    line_mul,ite_true,smul_smul,add_smul,mul_comm t r]
  abel

theorem radial_gram :
    (u.radial a r)ᴴ * u.radial a r = 1 + (2*r+r^2) • u.line a a := by
  rw [radial_adj,radial_mul,radial,← two_mul,← sq]

theorem tilt_expand : u.tilt a b r =
    1 + (r • u.line a b + r • u.line b a + r^2 • u.line a a) := by
  simp only [tilt,shift,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    line_mul,ite_true,smul_smul,sq]
  abel

variable {a b}

theorem shift_mul (h : a ≠ b) :
    u.shift a b r * u.shift a b (-r) = 1 := by
  simp only [shift,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    line_mul,ite_eq_right (Ne.symm h),smul_zero]
  simp only [neg_smul]
  abel

theorem tilt_inv (h : a ≠ b) : u.tilt a b r * u.tilt b a (-r) = 1 := by
  rw [tilt,tilt,← mul_assoc,mul_assoc _ (u.shift b a r),shift_mul _ _ (Ne.symm h),
    mul_one,shift_mul _ _ h]

theorem tilt_det (h : a ≠ b) : (u.tilt a b r).det = 1 := by
  rw [tilt,shift,shift,Matrix.det_mul,u.line_det h,u.line_det (Ne.symm h),one_mul]

theorem tilt_pd (h : a ≠ b) : (u.tilt a b r).PosDef := by
  have hp : (u.tilt a b r).PosSemidef := by
    rw [tilt,← u.shift_adj a b r]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  exact hp.posDef_iff_det_ne_zero.mpr (by rw [u.tilt_det r h]; exact one_ne_zero)

theorem tilt_gram (h : a ≠ b) : (u.tilt a b r)ᴴ * u.tilt a b r =
    1 + ((3*r^2+r^4) • u.line a a + r^2 • u.line b b +
      (2*r+r^3) • u.line a b + (2*r+r^3) • u.line b a) := by
  rw [tilt_adj]
  simp only [tilt_expand,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    line_mul,ite_true,h,Ne.symm h,ite_false,smul_zero,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,Matrix.zero_apply]
  ring

end QuantumSwitch.Accuracy.Optimal.Moments.Axes
