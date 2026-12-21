import Accuracy.Optimal.Precision.Program.Damping
import Accuracy.Optimal.Precision.Program.Surplus

/-!
# Compensation on the actual B device

The ordinary retraction is unchanged, including its arbitrary input
outside the code space. The loss does not read the reset register.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

theorem drain_block (g : Bit) (w : Fin k → ℂ) :
    drain g w (1/4) = Matrix.fromBlocks (debit g w) 0 0 (0 : CMatrix Unit) := by
  rw [drain,keepRaw_back,Iso.back,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    show star (bell 3) = bell 3 from conj_bell 3,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,smul_smul,bell_sq]
  ext (i|i) (j|j) <;> simp [debit,factorOn,Complex.real_smul]
  ring

def guard (K : ℕ) (g : Bit) (w : Fin k → ℂ) : CMatrix (Env k K) :=
  (1 : CMatrix (Reset k K)) ⊗ₖ (1 - drain g w (1/4))

theorem guard_eq (g : Bit) (w : Fin k → ℂ) :
    guard K g w = 1 - effective (debit g w) := by
  rw [guard,right_sub,Matrix.one_kronecker_one,drain_block]
  congr 1
  ext ⟨r,i|i⟩ ⟨s,j|j⟩ <;> simp [effective,Matrix.one_apply,ite_mul]

theorem damped_change (C : CMatrix (Env k K)) (A : Box k K) :
    innerStep (T := Device k K) A (changeRecord (1 - C) A) =
      innerStep (T := Device k K) A A -
      innerStep (T := Device k K) A (changeRecord C A) := by
  have h (e : Env k K) : changeRecord (T := Device k K) (1 - C) A e =
      A e - changeRecord (T := Device k K) C A e := by
    simp [changeRecord,Matrix.one_apply,sub_smul,Finset.sum_sub_distrib,ite_smul]
  simp only [innerStep,h,Matrix.mul_sub,Finset.sum_sub_distrib]

variable [NeZero k] [NeZero K]

def freshBox (F : Frames k K) (U : CMatrix (Data k)) : Box k K :=
  install (freshCore F U) 1

theorem freshBox_unit (F : Frames k K) : freshBox F F.U.val = boxB F := rfl

theorem box_bound (F : Frames k K) (g : Bit) (hw : lengthSq w = 1) :
    let A := freshBox F (F.U.val * groupShift g w (1/13))
    innerStep (T := Device k K) A (changeRecord (guard K g w) A) ≤ 1 := by
  dsimp only
  rw [guard_eq,damped_change,freshBox,alter_install,install_pull,install_pull]
  simp only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,← Finset.sum_sub_distrib]
  refine le_trans ?_ (retract_iso k K).le
  apply Finset.sum_le_sum
  intro f _
  have h := Iso.back_mono (retract f) (core_bound F g hw)
  rw [Iso.back,Iso.back,Matrix.mul_one,Matrix.mul_sub,Matrix.sub_mul] at h
  exact h


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
