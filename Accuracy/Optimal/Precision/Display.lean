import Accuracy.Optimal.Precision.Timeline

/-!
# Separating spectator labels from a bank history

A display inserts explicit spectator labels into a second history.
It preserves the bank at each label and therefore gives a canonical
reindexing of the underlying memory, even when its dimension depends
on all retirement outcomes.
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

open Moments

variable {R : ℕ}

def dressSigma {Y I : Type} (T : I → Type) :
    (Y × ((i : I) × T i)) ≃ ((j : Y × I) × T j.2) where
  toFun p := ⟨(p.1,p.2.1),p.2.2⟩
  invFun p := (p.1.1,⟨p.1.2,p.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

namespace Bank

def identify {D E : Bank k K} (R : ℕ) (h : D = E) : D.bundle R ≃ E.bundle R :=
  by cases h; exact Equiv.refl _

@[simp] theorem identify_self (D : Bank k K) (m : D.bundle R) :
    identify R (rfl : D = D) m = m := rfl

end Bank

namespace Routing

variable {D E : Bank k K} {F : Routing D R} {G : Routing E R}

structure Same (F : Routing D R) (G : Routing E R) : Prop where
  bank : D = E
  action : HEq F G

def Same.item (h : Same F G) : F.Item ≃ G.Item := by
  rcases h with ⟨rfl,h⟩
  cases h
  exact Equiv.refl _

theorem Same.bank_next (h : Same F G) (x : F.Item) :
    F.next x.1 = G.next (h.item x).1 := by
  rcases h with ⟨rfl,h⟩
  cases h
  rfl

theorem Same.merge (h : Same F G) (r : Release k) (x : F.Item)
    (n : (F.next x.1).bundle R) (e : Raw k) (m : D.bundle R) :
    G.merge (r,⟨h.item x,Bank.identify R (h.bank_next x) n⟩)
      (e,Bank.identify R h.bank m) = F.merge (r,⟨x,n⟩) (e,m) := by
  rcases h with ⟨rfl,h⟩
  cases h
  rfl

end Routing

namespace Epoch

structure Display (Y : Type) (E F : Epoch k K) where
  rep : Y × E.hist ≃ F.hist
  bank : ∀ y i, E.bank i = F.bank (rep (y,i))

namespace Display

variable {Y : Type} {E F : Epoch k K} (d : Display Y E F)

def showState (R : ℕ) : Y × E.state R ≃ F.state R :=
  (dressSigma (Y := Y) (fun i => (E.bank i).bundle R)).trans
    (Equiv.sigmaCongr d.rep (fun p => Bank.identify R (d.bank p.1 p.2)))

theorem showState_value (y : Y) (i : E.hist) (m : (E.bank i).bundle R) :
    d.showState R (y,⟨i,m⟩) =
      ⟨d.rep (y,i),Bank.identify R (d.bank y i) m⟩ := rfl

def head : Y × E.Head ≃ F.Head where
  toFun p := (p.2.1,d.rep (p.1,p.2.2))
  invFun p := ((d.rep.symm p.2).1,p.1,(d.rep.symm p.2).2)
  left_inv p := by simp
  right_inv p := by simp

variable {G : E.Flow R} {H : F.Flow R}

def Agrees (d : Display Y E F) (G : E.Flow R) (H : F.Flow R) : Prop :=
  ∀ y i, Routing.Same (G i) (H (d.rep (y,i)))

def advance (h : d.Agrees G H) : Display Y (E.advance G) (F.advance H) where
  rep := (dressSigma (Y := Y) (fun i : E.Head => (G i.2).Item)).trans
    (Equiv.sigmaCongr d.head fun p => (h p.1 p.2.2).item)
  bank y i := (h y i.1.2).bank_next i.2

theorem advance_value (h : d.Agrees G H) (y : Y) (i : E.Head) (x : (G i.2).Item) :
    (d.advance h).rep (y,⟨i,x⟩) =
      ⟨d.head (y,i),(h y i.2).item x⟩ := rfl

end Display

end Epoch

end QuantumSwitch.Accuracy.Optimal.Precision
