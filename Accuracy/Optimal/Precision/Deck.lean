import Accuracy.Optimal.Precision.Reindex

/-!
# Grouping the padded circuit into adjacent pairs

The state at each cut is a matrix from the initial register. Its
private environment labels are kept external. In particular the
argument works with replaced or differentiated matrices at any slots.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped Kronecker

variable {T X Y E : Register} {q : ℕ}

def timeA {q : ℕ} (s : Fin q) : Fin (2*q) := ⟨2*s.val, by omega⟩
def timeB {q : ℕ} (s : Fin q) : Fin (2*q) := ⟨2*s.val+1, by omega⟩

@[simp] theorem timeA_succ (s : Fin q) : timeA s.succ = (timeA s).succ.succ := rfl
@[simp] theorem timeB_succ (s : Fin q) : timeB s.succ = (timeB s).succ.succ := rfl
@[simp] theorem timeA_zero (q : ℕ) : timeA (0 : Fin (q+1)) = 0 := rfl
@[simp] theorem timeB_zero (q : ℕ) :
    timeB (0 : Fin (q+1)) = (0 : Fin (2*q+1)).succ := rfl

structure Round (T X Y : Register) where
  R : Register
  S : Register
  U : Matrix (T × R) X ℂ
  V : Matrix (T × S) (T × R) ℂ
  D : Matrix Y (T × S) ℂ
  isoU : Uᴴ * U = 1
  isoV : Vᴴ * V = 1
  isoD : Dᴴ * D = 1

def Round.apply (P : Round T X Y) (A B : CMatrix T) : Matrix Y X ℂ :=
  P.D * ((B ⊗ₖ (1 : CMatrix P.S)) * P.V) * ((A ⊗ₖ (1 : CMatrix P.R)) * P.U)

structure Deck (T X Y E : Register) (q : ℕ) where
  live : Fin (q+1) → Register
  first : Matrix (live 0) X ℂ
  gate : (s : Fin q) → Round T (live s.castSucc) (live s.succ)
  last : E → Matrix Y (live (Fin.last q)) ℂ
  first_iso : firstᴴ * first = 1
  last_iso : ∑ e, (last e)ᴴ * last e = 1

namespace Deck

variable (P : Deck T X Y E q)

def advance (A : Fin (2*q) → CMatrix T) (s : Fin q) :
    Matrix (P.live s.succ) (P.live s.castSucc) ℂ :=
  (P.gate s).apply (A (timeA s)) (A (timeB s))

def partialAmp (A : Fin (2*q) → CMatrix T) :
    (s : Fin (q+1)) → Matrix (P.live s) X ℂ :=
  Fin.induction (motive := fun s => Matrix (P.live s) X ℂ)
    P.first (fun s M => P.advance A s * M)

@[simp] theorem partialAmp_zero (A : Fin (2*q) → CMatrix T) :
    P.partialAmp A 0 = P.first := rfl

theorem partialAmp_succ (A : Fin (2*q) → CMatrix T) (s : Fin q) :
    P.partialAmp A s.succ = P.advance A s * P.partialAmp A s.castSucc := by
  rw [partialAmp, Fin.induction_succ]

def amp (A : Fin (2*q) → CMatrix T) (e : E) : Matrix Y X ℂ :=
  P.last e * P.partialAmp A (Fin.last q)

def stop (D : E → Matrix Y X ℂ) (hD : ∑ e, (D e)ᴴ * D e = 1) :
    Deck T X Y E 0 where
  live _ := X
  first := 1
  gate s := Fin.elim0 s
  last := D
  first_iso := by simp
  last_iso := hD

@[simp] theorem stop_amp (D : E → Matrix Y X ℂ) (hD : ∑ e, (D e)ᴴ * D e = 1)
    (A : Fin (2*0) → CMatrix T) (e : E) :
    (stop D hD).amp A e = D e := by
  change D e * (1 : CMatrix X) = D e
  rw [Matrix.mul_one]

variable {R S : Register} (P : Deck T (T.tensor S) Y E q)
    (U : Matrix (T × R) X ℂ) (V : Matrix (T × S) (T × R) ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)

def extend (P : Deck T (T.tensor S) Y E q)
    (U : Matrix (T × R) X ℂ) (V : Matrix (T × S) (T × R) ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : Deck T X Y E (q+1) where
  live := (Fin.cons X P.live : Fin (q+2) → Register)
  first := (1 : CMatrix X)
  gate := Fin.cases
    (motive := fun s => Round T ((Fin.cons X P.live : Fin (q+2) → Register) s.castSucc) ((Fin.cons X P.live : Fin (q+2) → Register) s.succ))
    ⟨R,S,U,V,P.first,hU,hV,P.first_iso⟩ (fun s => P.gate s)
  last := P.last
  first_iso := show (1 : CMatrix X)ᴴ * (1 : CMatrix X) = 1 by simp
  last_iso := P.last_iso

theorem extend_partialAmp (A : Fin (2*(q+1)) → CMatrix T) (s : Fin (q+1)) :
    (P.extend U V hU hV).partialAmp A s.succ =
      P.partialAmp (fun i => A i.succ.succ) s *
        ((A (0 : Fin (2*q+1)).succ ⊗ₖ (1 : CMatrix S)) * V) *
        ((A 0 ⊗ₖ (1 : CMatrix R)) * U) := by
  induction s using Fin.induction with
  | zero =>
    rw [partialAmp_succ,partialAmp_zero]
    exact Matrix.mul_one _
  | succ s ih =>
    rw [partialAmp_succ, partialAmp_succ P]
    have h := congrArg (fun D : Matrix (P.live s.castSucc) X ℂ =>
      P.advance (fun i => A i.succ.succ) s * D) ih
    exact h.trans (by simp only [Matrix.mul_assoc])

theorem extend_amp (A : Fin (2*(q+1)) → CMatrix T) (e : E) :
    (P.extend U V hU hV).amp A e =
      P.amp (fun i => A i.succ.succ) e *
        ((A (0 : Fin (2*q+1)).succ ⊗ₖ (1 : CMatrix S)) * V) *
        ((A 0 ⊗ₖ (1 : CMatrix R)) * U) := by
  have h := congrArg (fun D : Matrix (P.live (Fin.last q)) X ℂ => P.last e * D)
    (P.extend_partialAmp U V hU hV A (Fin.last q))
  exact h.trans (by simp only [amp, Matrix.mul_assoc])

end Deck

theorem deck_of_comb (C : Comb T X Y (2*q)) :
    ∃ P : Deck T X Y C.env q, ∀ A e, P.amp A e = C.amp A e := by
  induction q generalizing X with
  | zero =>
    cases C with
    | finish E D hD => exact ⟨Deck.stop D hD,fun A e => Deck.stop_amp D hD A e⟩
  | succ q ih =>
    cases C with
    | step R U hU S =>
      cases S with
      | step R' V hV C =>
        obtain ⟨P,hP⟩ := ih C
        refine ⟨P.extend U V hU hV,fun A e => ?_⟩
        rw [Deck.extend_amp,hP]
        rfl

end QuantumSwitch.Accuracy.Optimal.Precision
