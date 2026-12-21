import Accuracy.Optimal.Precision.Deck

/-!
# Carrying the Bell half through every cut

A spectator can be added to any deck without changing its amplitude
on the original registers. Tensored identity factors are hidden only
by the displayed changes of the product order.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped Kronecker

namespace Iso

variable {U V W X Y Z : Type} [Fintype V] [Fintype Y]

theorem perm_mul (A : Matrix U V ℂ) (B : Matrix V W ℂ) (e : X ≃ U) (f : Y ≃ V)
    (g : Z ≃ W) : perm A e f * perm B f g = perm (A * B) e g := by
  ext x y
  exact f.sum_comp (fun v => A (e x) v * B v (g y))

variable {T R W : Register}

def assoc (T R W : Register) : T × (R × W) ≃ (T × R) × W :=
  (Equiv.prodAssoc _ _ _).symm

theorem extra (A : CMatrix T) (R W : Register) :
    (A ⊗ₖ (1 : CMatrix (R × W))) =
    perm ((A ⊗ₖ (1 : CMatrix R)) ⊗ₖ (1 : CMatrix W)) (assoc T R W) (assoc T R W) := by
  ext ⟨x,r,w⟩ ⟨y,s,z⟩
  rw [← Matrix.one_kronecker_one]
  exact (mul_assoc _ _ _).symm

theorem both {U V W Z : Type} [Fintype V] [Fintype Z] [DecidableEq Z]
    (A : Matrix U V ℂ) (B : Matrix V W ℂ) :
    (A ⊗ₖ (1 : CMatrix Z)) * (B ⊗ₖ (1 : CMatrix Z)) = (A * B) ⊗ₖ (1 : CMatrix Z) := by
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]

end Iso

variable {T X Y E : Register} {q : ℕ}

namespace Round

variable (P : Round T X Y) (W : Register)

def attach : Round T (X.tensor W) (Y.tensor W) where
  R := P.R.tensor W
  S := P.S.tensor W
  U := Iso.perm (P.U ⊗ₖ (1 : CMatrix W)) (Iso.assoc T P.R W) (Equiv.refl _)
  V := Iso.perm (P.V ⊗ₖ (1 : CMatrix W)) (Iso.assoc T P.S W) (Iso.assoc T P.R W)
  D := Iso.perm (P.D ⊗ₖ (1 : CMatrix W)) (Equiv.refl _) (Iso.assoc T P.S W)
  isoU := Iso.perm_iso (Iso.right _ P.isoU) _ _
  isoV := Iso.perm_iso (Iso.right _ P.isoV) _ _
  isoD := Iso.perm_iso (Iso.right _ P.isoD) _ _

theorem attach_apply (A B : CMatrix T) :
    (P.attach W).apply A B = P.apply A B ⊗ₖ (1 : CMatrix W) := by
  change Iso.perm (P.D ⊗ₖ (1 : CMatrix W)) (Equiv.refl _) (Iso.assoc T P.S W) *
    ((B ⊗ₖ (1 : CMatrix (P.S × W))) *
      Iso.perm (P.V ⊗ₖ (1 : CMatrix W)) (Iso.assoc T P.S W) (Iso.assoc T P.R W)) *
    ((A ⊗ₖ (1 : CMatrix (P.R × W))) *
      Iso.perm (P.U ⊗ₖ (1 : CMatrix W)) (Iso.assoc T P.R W) (Equiv.refl _)) = _
  rw [Iso.extra A,Iso.extra B]
  simp only [Iso.perm_mul,Iso.both]
  rfl

end Round

namespace Deck

variable (P : Deck T X Y E q) (W : Register)

def attach : Deck T (X.tensor W) (Y.tensor W) E q where
  live s := (P.live s).tensor W
  first := P.first ⊗ₖ (1 : CMatrix W)
  gate s := (P.gate s).attach W
  last e := P.last e ⊗ₖ (1 : CMatrix W)
  first_iso := Iso.right _ P.first_iso
  last_iso := by
    simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Iso.both]
    have hs : (∑ e, ((P.last e)ᴴ * P.last e) ⊗ₖ (1 : CMatrix W)) =
        (∑ e, (P.last e)ᴴ * P.last e) ⊗ₖ (1 : CMatrix W) := by
      ext x y
      simp [Matrix.sum_apply,Finset.sum_mul]
    rw [hs,P.last_iso]
    exact Matrix.one_kronecker_one

theorem attach_partial (A : Fin (2*q) → CMatrix T) (s : Fin (q+1)) :
    (P.attach W).partialAmp A s = P.partialAmp A s ⊗ₖ (1 : CMatrix W) := by
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    rw [partialAmp_succ,partialAmp_succ P]
    exact (congrArg₂ (fun B : Matrix (P.live s.succ × W) (P.live s.castSucc × W) ℂ =>
      fun C : Matrix (P.live s.castSucc × W) (X × W) ℂ => B * C)
        ((P.gate s).attach_apply W (A (timeA s)) (A (timeB s))) ih).trans (Iso.both _ _)

theorem attach_amp (A : Fin (2*q) → CMatrix T) (e : E) :
    (P.attach W).amp A e = P.amp A e ⊗ₖ (1 : CMatrix W) := by
  exact (congrArg (fun C : Matrix (P.live (Fin.last q) × W) (X × W) ℂ =>
      (P.last e ⊗ₖ (1 : CMatrix W)) * C) (P.attach_partial W A _)).trans (Iso.both _ _)

end Deck

end QuantumSwitch.Accuracy.Optimal.Precision
