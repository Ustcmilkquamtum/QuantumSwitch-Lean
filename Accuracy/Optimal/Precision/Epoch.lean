import Accuracy.Optimal.Precision.Merge

/-!
# An epoch of the adaptive private instrument

The history register records a basis label of the private complement.
No released A register is part of the history. Projectors, calibrations
and later submissions depend on the retained pool data alone.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 32768

variable {R : ℕ}

structure Epoch (k K : ℕ) where
  hist : Register
  bank : hist → Bank k K

namespace Epoch

variable (E : Epoch k K)

abbrev state (R : ℕ) := Register.of ((i : E.hist) × (E.bank i).bundle R)

def value (V : BankValue k K R) : CMatrix (E.state R) :=
  Matrix.blockDiagonal' (fun i : E.hist => V (E.bank i))

theorem value_one (R : ℕ) : E.value (R := R) (fun _ => 1) = 1 := Matrix.blockDiagonal'_one

theorem value_lower {V : BankValue k K R} (h : ∀ D, 1 ≤ V D) : 1 ≤ E.value V := by
  rw [← E.value_one]
  exact Sector.mono (fun i => h (E.bank i))

abbrev Flow (R : ℕ) := (i : E.hist) → Routing (E.bank i) R

variable (F : E.Flow R)

abbrev Head := Reset k K × E.hist

abbrev advance : Epoch k K where
  hist := Register.of ((i : E.Head) × (F i.2).Item)
  bank j := (F j.1.2).next j.2.1

def prior : Env k K × E.state R ≃ (i : E.Head) × Raw k × (E.bank i.2).bundle R where
  toFun p := ⟨(p.1.1,p.2.1),p.1.2,p.2.2⟩
  invFun p := ((p.1.1,p.2.1),⟨p.1.2,p.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

def later : Release k × (E.advance F).state R ≃
    (i : E.Head) × Release k × (F i.2).Archive where
  toFun p := ⟨p.2.1.1,p.1,⟨p.2.1.2,p.2.2⟩⟩
  invFun p := (p.2.1,⟨⟨p.1,p.2.2.1⟩,p.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

def step : ADevice k K (E.state R) ((E.advance F).state R) :=
  Iso.perm (Matrix.blockDiagonal' (fun i : E.Head => (F i.2).merge))
    (E.later F) E.prior

theorem step_iso (hf : ∀ i, (F i).Valid) : (E.step F)ᴴ * E.step F = 1 := by
  apply Iso.perm_iso
  rw [Matrix.blockDiagonal'_conjTranspose,← Matrix.blockDiagonal'_mul]
  have hh (i : E.Head) : (F i.2).mergeᴴ * (F i.2).merge = 1 :=
    (F i.2).merge_iso (hf i.2)
  simp only [hh]
  exact Matrix.blockDiagonal'_one

theorem before_value (V : BankValue k K R) :
    (1 : CMatrix (Env k K)) ⊗ₖ E.value V =
      Iso.perm (Matrix.blockDiagonal' (fun i : E.Head =>
        (1 : CMatrix (Raw k)) ⊗ₖ V (E.bank i.2))) E.prior E.prior := by
  ext ⟨⟨r,x⟩,i,m⟩ ⟨⟨s,y⟩,j,n⟩
  by_cases hi : i = j
  · subst j
    by_cases hr : r = s
    · subst s
      simp [value,Iso.perm,prior,Matrix.one_apply]
    · have he : (r,i) ≠ (s,i) := by simp [hr]
      simp [value,Iso.perm,prior,hr,Matrix.blockDiagonal'_apply_ne _ _ _ he]
  · have he : (r,i) ≠ (s,j) := by simp [hi]
    simp [value,Iso.perm,prior,Matrix.blockDiagonal'_apply_ne _ _ _ he,
      Matrix.blockDiagonal'_apply_ne _ _ _ hi]

theorem after_value (U : CMatrix (Release k)) (V : BankValue k K R) :
    U ⊗ₖ (E.advance F).value V =
      Iso.perm (Matrix.blockDiagonal' (fun i : E.Head => U ⊗ₖ (F i.2).archiveValue V))
        (E.later F) (E.later F) := by
  ext ⟨r,⟨i,x⟩,m⟩ ⟨s,⟨j,y⟩,n⟩
  by_cases hi : i = j
  · subst j
    by_cases hx : x = y
    · subst y
      simp [value,Iso.perm,later,Routing.archiveValue,advance]
    · have he : (⟨i,x⟩ : (E.advance F).hist) ≠ ⟨i,y⟩ := by simpa
      simp [value,Iso.perm,later,Routing.archiveValue,Matrix.blockDiagonal'_apply_ne _ _ _ he,
        Matrix.blockDiagonal'_apply_ne _ _ _ hx]
  · have he : (⟨i,x⟩ : (E.advance F).hist) ≠ ⟨j,y⟩ := fun h => hi (congrArg Sigma.fst h)
    simp [value,Iso.perm,later,Matrix.blockDiagonal'_apply_ne _ _ _ he,
      Matrix.blockDiagonal'_apply_ne _ _ _ hi]

theorem step_back (U : CMatrix (Release k)) (V : BankValue k K R) :
    Iso.back (E.step F) (U ⊗ₖ (E.advance F).value V) =
      Iso.perm (Matrix.blockDiagonal' (fun i : E.Head => (F i.2).pull U V)) E.prior E.prior := by
  rw [step,after_value,Iso.back_perm,Sector.back]
  congr 2
  exact funext (fun i => (F i.2).merge_back U V)

theorem step_le {U : CMatrix (Release k)} {V : BankValue k K R}
    (h : ∀ i, (F i).pull U V ≤ (1 : CMatrix (Raw k)) ⊗ₖ V (E.bank i)) :
    Iso.back (E.step F) (U ⊗ₖ (E.advance F).value V) ≤
      (1 : CMatrix (Env k K)) ⊗ₖ E.value V := by
  rw [step_back,before_value]
  exact Iso.perm_mono _ (Sector.mono (fun i => h i.2))

theorem step_eq {U : CMatrix (Release k)} {V : BankValue k K R}
    (h : ∀ i, (F i).pull U V = (1 : CMatrix (Raw k)) ⊗ₖ V (E.bank i)) :
    Iso.back (E.step F) (U ⊗ₖ (E.advance F).value V) =
      (1 : CMatrix (Env k K)) ⊗ₖ E.value V := by
  rw [step_back,before_value]
  simp only [h]

end Epoch

end QuantumSwitch.Accuracy.Optimal.Precision
