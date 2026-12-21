import Accuracy.Optimal.Precision.Signed
import Accuracy.Optimal.Moments.Plane

/-! # The inverse for a signed two-direction tilt -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Lower Lower.Frame Moments Precision

variable {k : ℕ} {c d : Bit} {u w : Fin k → ℂ} {t : ℝ}

def linkAxes (c : Bit) (hu : weight u = 1) (hw : weight w = 1) : Axes k where
  dir i := if i = c then u else w
  unit i := by split <;> assumption

theorem line_off_eq (a : Axes k) (c d : Bit) :
    a.line c d = off c d (vecMulVec (a.dir c) (star (a.dir d))) := by
  ext i j
  rw [a.line_entry,off_entry]
  rfl

theorem tiltLink_lines (h : c ≠ d) (hu : weight u = 1) (hw : weight w = 1) (t : ℝ) :
    tiltLink c d u w t =
      t • ((linkAxes c hu hw).line c d + (linkAxes c hu hw).line d c) := by
  rw [← Axes.line_adj _ c d,line_off_eq]
  simp [linkAxes,tiltLink,h.symm]

theorem tiltLink_inverse (h : c ≠ d) (hu : weight u = 1) (hw : weight w = 1)
    (ht : t^2 < 1) :
    (1 - tiltLink c d u w t)⁻¹ =
      1 + (t/(1-t^2)) • (off c d (vecMulVec u (star w)) + (off c d (vecMulVec u (star w)))ᴴ)
      + (t^2/(1-t^2)) • (off c c (vecMulVec u (star u)) + off d d (vecMulVec w (star w))) := by
  let a := linkAxes c hu hw
  let X := a.line c d + a.line d c
  let Y := a.line c c + a.line d d
  have hx : X = off c d (vecMulVec u (star w)) + (off c d (vecMulVec u (star w)))ᴴ := by
    rw [show X = a.line c d + a.line d c from rfl,← Axes.line_adj _ c d,line_off_eq]
    simp [a,linkAxes,h.symm]
  have hy : Y = off c c (vecMulVec u (star u)) + off d d (vecMulVec w (star w)) := by
    simp [Y,line_off_eq,a,linkAxes,h.symm]
  have hxx : X * X = Y := by
    simp [X,Y,Matrix.add_mul,Matrix.mul_add,Axes.line_mul,h,h.symm,add_comm]
  have hxy : X * Y = X := by
    simp [X,Y,Matrix.add_mul,Matrix.mul_add,Axes.line_mul,h,h.symm,add_comm]
  have h₀ : 1-t^2 ≠ 0 := by linarith
  have h₁ : t/(1-t^2) = t+t*(t^2/(1-t^2)) := by field_simp; ring
  have h₂ : t^2/(1-t^2) = t*(t/(1-t^2)) := by ring
  apply Matrix.inv_eq_right_inv
  rw [← hx,← hy,show tiltLink c d u w t = t • X from tiltLink_lines h hu hw t,
    Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_add,
    Matrix.mul_one,Matrix.mul_smul,Matrix.mul_smul,hxx,hxy,smul_add t,smul_add t,smul_smul,
    smul_smul,show (t/(1-t^2)) • X = t • X + (t*(t^2/(1-t^2))) • X from
      by rw [← add_smul,← h₁],show (t^2/(1-t^2)) • Y = (t*(t/(1-t^2))) • Y from
      congrArg (fun z : ℝ => z • Y) h₂]
  abel

end QuantumSwitch.Accuracy.Optimal.Shared
