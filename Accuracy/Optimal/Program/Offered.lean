import Accuracy.Optimal.Program.Stretch
import Accuracy.Optimal.Precision.Helper

/-! # The exact helper instrument for a copied coordinate -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Precision
variable {k R : ℕ} [NeZero k] {g : Bit} {w : Fin k → ℂ} {ρ : ℝ}
open Precision.Program
variable (H : Bank k 0)

def actual (j : Bit) (V : BankValue k 0 R) :=
  ∑ o : H.Outcome R (bx 0 j), Iso.back (H.submit (bx 0 j) o) (V (H.change (bx 0 j) o))

abbrev value (R : ℕ) (g : Bit) (w : Fin k → ℂ) : BankValue k 0 R :=
  budget R g w (1/4)

theorem actual_at (hr : k ≤ R) (hw : lengthSq w = 1) (g : Bit) :
    actual H g (value R g w) ≤ damp w (1/4) ⊗ₖ value R g w H :=
  submit_target H g hr hw.le (by norm_num) le_rfl

theorem actual_off (hr : k ≤ R) (w : Fin k → ℂ) {j : Bit} (hj : j ≠ g) :
    actual H j (value R g w) = (1 : CMatrix (Fin k)) ⊗ₖ value R g w H :=
  submit_other H ((NeZero.pos k).trans_le hr) (by simp [bx,hj])

theorem actual_le (hr : k ≤ R) (hw : lengthSq w = 1) (g j : Bit) :
    actual H j (value R g w) ≤ (1 : CMatrix (Fin k)) ⊗ₖ value R g w H := by
  by_cases e : j = g
  · subst j
    apply (actual_at H hr hw g).trans
    exact kron_mono_left (positive ((NeZero.pos k).trans_le hr) hw.le (by norm_num) le_rfl H).posSemidef
      (sub_le_self _ (smul_nonneg (by norm_num) (ray_nonneg _)))
  exact (actual_off H hr w e).le

def reflectGroup (H : Bank k 0) (R : ℕ) (j : Bit) :=
  (inc k j)ᴴ ⊗ₖ (1 : CMatrix (H.bundle R))

omit [NeZero k] in
theorem lift_inc (j : Bit) (A : CMatrix (Fin k)) (B : CMatrix (H.bundle R)) :
    Iso.back (reflectGroup H R j) (A ⊗ₖ B) = (inc k j * A * (inc k j)ᴴ) ⊗ₖ B := by
  simp only [Iso.back,reflectGroup,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]

end QuantumSwitch.Accuracy.Optimal.Program
