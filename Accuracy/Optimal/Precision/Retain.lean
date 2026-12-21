import Accuracy.Optimal.Precision.EpochCross

/-!
# Keeping B releases as part of the external register
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 32768

variable {R : ℕ}

namespace Epoch

variable (E : Epoch k K)

abbrev retain : Epoch k K where
  hist := Register.of (Release k × E.hist)
  bank p := E.bank p.2

def expose : E.retain.state R ≃ Release k × E.state R where
  toFun y := (y.1.1,⟨y.1.2,y.2⟩)
  invFun y := ⟨(y.1,y.2.1),y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem retain_value (V : BankValue k K R) :
    E.retain.value V =
      Iso.perm ((1 : CMatrix (Release k)) ⊗ₖ E.value V) E.expose E.expose := by
  ext ⟨⟨r,i⟩,m⟩ ⟨⟨s,j⟩,n⟩
  by_cases hi : i = j
  · subst j
    by_cases hr : r = s
    · subst s
      simp [value,Iso.perm,expose]
    · have he : (r,i) ≠ (s,i) := by simp [hr]
      simp [value,Iso.perm,expose,hr,Matrix.blockDiagonal'_apply_ne _ _ _ he]
  · have he : (r,i) ≠ (s,j) := by simp [hi]
    simp [value,Iso.perm,expose,Matrix.blockDiagonal'_apply_ne _ _ _ he,
      Matrix.blockDiagonal'_apply_ne _ _ _ hi]

variable (F : E.Flow R)

def close : BDevice k K (E.state R) ((E.advance F).retain.state R) :=
  Iso.perm (E.step F) (E.advance F).expose (Equiv.refl _)

theorem close_iso (hf : ∀ i, (F i).Valid) : (E.close F)ᴴ * E.close F = 1 :=
  Iso.perm_iso (E.step_iso F hf) _ _

theorem close_back (V : BankValue k K R) :
    Iso.back (E.close F) ((E.advance F).retain.value V) =
      Iso.back (E.step F) ((1 : CMatrix (Release k)) ⊗ₖ (E.advance F).value V) := by
  rw [close,retain_value,Iso.back_perm]
  rfl

theorem close_eq {V : BankValue k K R}
    (h : ∀ i, (F i).pull 1 V = (1 : CMatrix (Raw k)) ⊗ₖ V (E.bank i)) :
    Iso.back (E.close F) ((E.advance F).retain.value V) =
      (1 : CMatrix (Env k K)) ⊗ₖ E.value V := by
  rw [close_back]
  exact E.step_eq F h

end Epoch

end QuantumSwitch.Accuracy.Optimal.Precision
