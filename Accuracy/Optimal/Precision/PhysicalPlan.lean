import Accuracy.Optimal.Precision.StageOperator
import Accuracy.Optimal.Precision.Transcript

/-!
# Realizing a fixed adaptive comb with two explicit tapes
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript

variable {q : ℕ}

abbrev PhysicalDeck (C : Circuit k K (2*q)) :=
  Deck (Device k K) (Device k K).controlled (Device k K).controlled C.env q

structure PhysicalPlan (C : Circuit k K (2*q)) (P : Recording k K q) (d : P.live 0) where
  deck : PhysicalDeck C
  exact_amp : ∀ A e, deck.amp A e = C.amp A e
  tapes : DoubleTape k K q
  display : tapes.Identifies P d

namespace PhysicalPlan

variable {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
    (L : PhysicalPlan C P d)

def ofTapes {D : DoubleTape k K q} (u : D.Identifies P d) (C : Circuit k K (2*q)) :
    PhysicalPlan C P d where
  deck := (deck_of_comb C).choose
  exact_amp := (deck_of_comb C).choose_spec
  tapes := D
  display := u

abbrev Final (C : Circuit k K (2*q)) (P : Recording k K q) :=
  WireOut k K × Capture.Hidden k (P.HistorySpace C.env)

abbrev live (s : Fin (q+1)) :=
  Boundary k s.val s.val (L.deck.live s) (L.tapes.live s)

abbrev mid (s : Fin q) :=
  Boundary k (s.val+1) s.val (L.deck.gate s).firstWire (L.tapes.mid s)

def terminal : Final C P ≃
    Transcript k q q × (C.env × WireOut k K) × L.tapes.End where
  toFun u :=
    let v := (L.display.live (Fin.last q)).symm u.2.1.2.1
    ((u.2.1.1,v.1,u.2.2),(u.2.1.2.2,u.1),v.2)
  invFun u :=
    (u.2.1.2,(u.1.1,L.display.live (Fin.last q) (u.1.2.1,u.2.2),u.2.1.1),u.1.2.2)
  left_inv u := by simp
  right_inv u := by simp

def close : Matrix (Final C P) (L.live (Fin.last q)) ℂ :=
  Iso.perm ((1 : CMatrix (Transcript k q q)) ⊗ₖ
    (Iso.expose L.deck.last ⊗ₖ (1 : CMatrix L.tapes.End)))
    L.terminal (Equiv.refl _)

theorem close_iso : L.closeᴴ * L.close = 1 :=
  Iso.perm_iso (Iso.left _ (Iso.right _ (Iso.expose_iso L.deck.last_iso))) _ _

def first (M : Box k K) (s : Fin q) : Matrix (L.mid s) (L.live s.castSucc) ℂ :=
  rollout (Y := (L.deck.gate s).firstWire) (snocA k s.val s.val)
    ((L.deck.gate s).firstCall M) (L.tapes.A s)

def second (M : Box k K) (s : Fin q) : Matrix (L.live s.succ) (L.mid s) ℂ :=
  rollout (X := (L.deck.gate s).firstWire) (snocB k (s.val+1) s.val)
    ((L.deck.gate s).secondCall M) (L.tapes.B s)

theorem first_iso {M : Box k K} (h : innerStep (T := Device k K) M M = 1) (s : Fin q) :
    (L.first M s)ᴴ * L.first M s = 1 :=
  rollout_iso _ _ _ ((L.deck.gate s).firstCall_iso h) (L.tapes.isoA s)

theorem second_iso {M : Box k K} (h : innerStep (T := Device k K) M M = 1) (s : Fin q) :
    (L.second M s)ᴴ * L.second M s = 1 :=
  rollout_iso _ _ _ ((L.deck.gate s).secondCall_iso h) (L.tapes.isoB s)

variable [NeZero k] [NeZero K]

def plan (G : Geometry k) (O : Angles k K) (F : Frames k K) : TwoStage q (Final C P) where
  live := L.live
  mid := L.mid
  A := L.first (boxA G O F)
  B := L.second (boxB F)
  finish := L.close
  isoA := L.first_iso (boxA_iso _ _ _)
  isoB := L.second_iso (boxB_iso _)
  isoEnd := L.close_iso

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
