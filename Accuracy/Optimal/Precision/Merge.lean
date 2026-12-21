import Accuracy.Optimal.Precision.Signal
import Accuracy.Optimal.Precision.Sector

/-!
# Coherent storage of every private label

The amplitudes of distinct branches occupy orthogonal summands.
The branch labels need no dephasing. They can remain quantum
registers and serve as controls of subsequent memory updates.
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

namespace Routing

variable {R : ℕ} {D : Bank k K} (F : Routing D R)

abbrev Item := (x : F.label) × F.junk x
abbrev saved (a : F.Item) := (F.next a.1).bundle R
abbrev Archive := (a : F.Item) × F.saved a

def unfoldItem : Release k × F.Archive ≃
    (x : F.label) × Release k × F.junk x × (F.next x).bundle R where
  toFun p := ⟨p.2.1.1,p.1,p.2.1.2,p.2.2⟩
  invFun p := (p.2.1,⟨⟨p.1,p.2.2.1⟩,p.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

def merge : Matrix (Release k × F.Archive) (Raw k × D.bundle R) ℂ :=
  Iso.perm (Sector.fan F.action) F.unfoldItem (Equiv.refl _)

def archiveValue (V : BankValue k K R) : CMatrix F.Archive :=
  Matrix.blockDiagonal' (fun a : F.Item => V (F.next a.1))

theorem archive_one : F.archiveValue (fun _ => 1) = 1 := Matrix.blockDiagonal'_one

theorem merge_entry (r : Release k) (x : F.label) (z : F.junk x)
    (n : (F.next x).bundle R) (e : Raw k) (m : D.bundle R) :
    F.merge (r,⟨⟨x,z⟩,n⟩) (e,m) = F.action x (r,z,n) (e,m) := rfl

theorem archive_expand (U : CMatrix (Release k)) (V : BankValue k K R) :
    U ⊗ₖ F.archiveValue V =
      Iso.perm (Matrix.blockDiagonal' (fun x : F.label =>
        U ⊗ₖ ((1 : CMatrix (F.junk x)) ⊗ₖ V (F.next x)))) F.unfoldItem F.unfoldItem := by
  ext ⟨r,⟨x,z⟩,n⟩ ⟨s,⟨y,w⟩,m⟩
  by_cases h : x = y
  · subst y
    by_cases hw : z = w
    · subst w
      simp [archiveValue,Iso.perm,unfoldItem]
    · have ho : (⟨x,z⟩ : F.Item) ≠ ⟨x,w⟩ := by simpa
      simp [archiveValue,Iso.perm,unfoldItem,hw,
        Matrix.blockDiagonal'_apply_ne _ _ _ ho]
  · have ho : (⟨x,z⟩ : F.Item) ≠ ⟨y,w⟩ := fun he => h (congrArg Sigma.fst he)
    simp [archiveValue,Iso.perm,unfoldItem,Matrix.blockDiagonal'_apply_ne _ _ _ ho,
      Matrix.blockDiagonal'_apply_ne _ _ _ h]

theorem merge_back (U : CMatrix (Release k)) (V : BankValue k K R) :
    Iso.back F.merge (U ⊗ₖ F.archiveValue V) = F.pull U V := by
  rw [F.archive_expand,merge,Iso.back_perm,Sector.fan_back]
  rfl

theorem merge_iso (hf : F.Valid) : F.mergeᴴ * F.merge = 1 := by
  have h := F.merge_back 1 (fun _ => 1)
  rw [archive_one,Matrix.one_kronecker_one,Iso.back_identity] at h
  exact h.trans (F.valid_iff.mp hf)

theorem merge_emits {G : Geometry k} (he : F.Emits G)
    (m : D.bundle R) (n : F.Archive) :
    Signal K G (fun u v => F.merge (some u,n) (.inl v,m)) :=
  he n.1.1 m (n.1.2,n.2)

end Routing

end QuantumSwitch.Accuracy.Optimal.Precision
