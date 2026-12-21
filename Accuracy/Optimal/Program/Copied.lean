import Accuracy.Optimal.Program.Offered
import Accuracy.Optimal.Precision.Program.Step

/-! # Reassemble the two orthogonally flagged groups -/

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

def copied (V : BankValue k 0 R) :=
  ∑ j : Bit, Iso.back (reflectGroup H R j) (actual H j V)

def ordinary (A : CMatrix (H.bundle R)) := (1 : CMatrix (Data k)) ⊗ₖ A

def picked (g : Bit) (w : Fin k → ℂ) (A : CMatrix (H.bundle R)) :=
  (inc k g * ray w * (inc k g)ᴴ) ⊗ₖ A

theorem copied_le (hr : k ≤ R) (hw : lengthSq w = 1) (g : Bit) :
    copied H (value R g w) ≤ ordinary H (value R g w H) -
      (1/4:ℝ) • picked H g w (value R g w H) := by
  let V := value R g w
  let W (j : Bit) := (inc k j * (inc k j)ᴴ) ⊗ₖ V H
  have hj (j : Bit) : Iso.back (reflectGroup H R j) (actual H j V) ≤
      W j - (if j = g then (1/4:ℝ) • picked H g w (V H) else 0) := by
    by_cases e : j = g
    · subst j
      rw [ite_eq_left rfl]
      apply (Iso.back_mono _ (actual_at H hr hw g)).trans_eq
      rw [lift_inc,damp,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul]
      rw [left_sub,Matrix.smul_kronecker]
      rfl
    rw [actual_off H hr w e,lift_inc,Matrix.mul_one,ite_eq_right e,sub_zero]
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => hj j).trans_eq ?_
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,W,← Iso.right_sum,blocks_all]
  rfl

end QuantumSwitch.Accuracy.Optimal.Program
