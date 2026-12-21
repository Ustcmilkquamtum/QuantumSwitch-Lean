import Accuracy.Optimal.Precision.Shutter

/-!
# Carrying a primary test and a blank outcome through the memory
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared Gaussian Moments
open scoped MatrixOrder ComplexOrder Kronecker

section Carry

variable {X Y M : Type} [Fintype X] [Fintype Y] [Fintype M] [DecidableEq Y]
    [DecidableEq M]

def carry (M : Type) [DecidableEq M] (A : Matrix (Release k × Y) X ℂ) :
    Matrix (Release k × Y × M) (X × M) ℂ :=
  Iso.perm (A ⊗ₖ (1 : CMatrix M)) (Equiv.prodAssoc _ _ _).symm (Equiv.refl _)

omit [Fintype X] [DecidableEq Y] in
theorem carry_back (A : Matrix (Release k × Y) X ℂ) (B : CMatrix (Release k)) (C : CMatrix Y)
    (V : CMatrix M) :
    Iso.back (carry M A) (B ⊗ₖ (C ⊗ₖ V)) = Iso.back A (B ⊗ₖ C) ⊗ₖ V := by
  have hh : B ⊗ₖ (C ⊗ₖ V) =
      Iso.perm ((B ⊗ₖ C) ⊗ₖ V) (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
    ext x y
    exact (mul_assoc _ _ _).symm
  rw [carry,hh,Iso.back_perm,Iso.back_kronecker,show Iso.back 1 V = V by simp [Iso.back]]
  rfl

omit [Fintype X] [DecidableEq Y] in
theorem carry_gram (A : Matrix (Release k × Y) X ℂ) :
    (carry M A)ᴴ * carry M A = (Aᴴ * A) ⊗ₖ (1 : CMatrix M) := by
  rw [carry,Iso.perm_gram,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rfl

def silentOutput (k : ℕ) (A : Matrix Y X ℂ) :
    Matrix (Release k × Y) X ℂ := blank k Y * A

omit [Fintype X] in
theorem silent_back (A : Matrix Y X ℂ) (R : CMatrix (Release k)) (V : CMatrix Y) :
    Iso.back (silentOutput k A) (R ⊗ₖ V) = R none none • Iso.back A V := by
  rw [silentOutput,Iso.back_comp,blank_back,Iso.back,Iso.back,Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype X] in
theorem silent_gram (A : Matrix Y X ℂ) (k : ℕ) :
    (silentOutput k A)ᴴ * silentOutput k A = Aᴴ * A := by
  rw [silentOutput]
  apply Iso.pull_chain
  apply BasisMap.iso
  intro x y
  simp

end Carry

def primaryTest (M : Register) (A : CMatrix (Record k)) (chosen : Bool) :
    Matrix (Release k × Raw k × M) (Raw k × M) ℂ :=
  carry M (shutter k chosen * keepRaw A)

theorem primaryTest_gram (M : Register) (A : CMatrix (Record k)) (chosen : Bool) :
    (primaryTest M A chosen)ᴴ * primaryTest M A chosen =
      ((keepRaw A)ᴴ * keepRaw A) ⊗ₖ (1 : CMatrix M) := by
  rw [primaryTest,carry_gram,Iso.pull_chain (shutter_iso k chosen)]

theorem primaryTest_back (M : Register) (A : CMatrix (Record k)) (chosen : Bool)
    (R : CMatrix (Release k)) (V : CMatrix M) :
    Iso.back (primaryTest M A chosen) (R ⊗ₖ ((1 : CMatrix (Raw k)) ⊗ₖ V)) =
      Iso.back (keepRaw A) (Iso.back (shutter k chosen)
        (R ⊗ₖ (1 : CMatrix (Raw k)))) ⊗ₖ V := by
  rw [primaryTest,carry_back,Iso.back_comp]

theorem primaryTest_cross (M : Register) (A : CMatrix (Record k)) (chosen : Bool)
    (u : Axes k) (i j : Data k) (V : CMatrix M) :
    Iso.back (primaryTest M A chosen) (u.unitOp i j ⊗ₖ ((1 : CMatrix (Raw k)) ⊗ₖ V)) =
      if chosen then
        Iso.back (keepRaw A) (move i.1 j.1 (crossEffect u i j)) ⊗ₖ V else 0 := by
  rw [primaryTest_back,shutter_cross]
  cases chosen <;> simp [Iso.back]

end QuantumSwitch.Accuracy.Optimal.Precision
