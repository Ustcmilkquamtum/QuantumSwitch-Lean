import Accuracy.TwoSidedCorrection.Arm
import Accuracy.TwoSidedCorrection.ReceiverNatural

/-!
# Wire frames for the retained-target arm

The physical pre- and postprocessing operate in target-first order.
The two holes act respectively on the receivers and on the retained
target. No query output is read by the intervening permutation.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix Program Auxiliary Ports QIT
open scoped Kronecker

noncomputable section

abbrev SenderFrame (T α σ r : Type) := (T × α × σ) × r

def oneLiveIn (T α σ r : Type) :
    (T × α × σ × r) ≃ SenderFrame T (Unit × α) σ r where
  toFun p := ((p.1,((),p.2.1),p.2.2.1),p.2.2.2)
  invFun p := (p.1.1,p.1.2.1.2,p.1.2.2,p.2)
  left_inv _ := rfl
  right_inv _ := rfl

def oneLiveOut (T α β σ r : Type) :
    ((T × β) × α × σ × r) ≃ SenderFrame T (β × α) σ r where
  toFun p := ((p.1.1,(p.1.2,p.2.1),p.2.2.1),p.2.2.2)
  invFun p := ((p.1.1,p.1.2.1.1),p.1.2.1.2,p.1.2.2,p.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {T X Y α β σ r : Type}

theorem reversed_query [DecidableEq α] (K : Matrix r r ℂ) :
    (K ⊗ₖ (1 : Matrix α α ℂ)).submatrix (Equiv.prodComm r α).symm (Equiv.prodComm r α).symm =
      spectator α K := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact mul_comm _ _

theorem one_query [DecidableEq α] [DecidableEq σ] [DecidableEq r] (D : Matrix (T × β) T ℂ) :
    (D ⊗ₖ (1 : Matrix (α × σ × r) (α × σ × r) ℂ)).submatrix
      (oneLiveOut T α β σ r).symm (oneLiveIn T α σ r).symm =
      withPorts σ r (attach α (live D)) := by
  ext ⟨⟨x,⟨b,u⟩,s⟩,i⟩ ⟨⟨y,⟨_,v⟩,t⟩,j⟩
  change D (x,b) y * (1 : Matrix (α × σ × r) (α × σ × r) ℂ) (u,s,i) (v,t,j) = _
  simp [withPorts, liftU, block, attach, live, Matrix.one_apply, ite_and, mul_ite]
  split_ifs <;> grind

variable [Fintype T] [Fintype X] [Fintype Y] [Fintype α] [Fintype β] [Fintype σ] [Fintype r]
  [DecidableEq T] [DecidableEq X] [DecidableEq Y] [DecidableEq α] [DecidableEq β]
  [DecidableEq σ] [DecidableEq r]

def oneFrame (P : ReferenceIsometry X (SenderFrame T (Unit × α) σ r))
    (F : ReferenceIsometry (SenderFrame T (β × α) σ r) Y) :
    Arm X Y r T (T × β) (T × (Unit × α) × σ) (α × σ × r) :=
  Arm.framed P F (Equiv.prodComm _ _) (oneLiveIn T α σ r) (oneLiveOut T α β σ r)

theorem oneFrame_fill (P : ReferenceIsometry X (SenderFrame T (Unit × α) σ r))
    (F : ReferenceIsometry (SenderFrame T (β × α) σ r) Y)
    (K : Matrix r r ℂ) (D : Matrix (T × β) T ℂ) :
    (oneFrame P F).fill K D =
      F.matrix * withPorts σ r (attach α (live D)) *
        spectator (T × (Unit × α) × σ) K * P.matrix := by
  rw [oneFrame, Arm.fill_framed, one_query, reversed_query]

end

end QuantumSwitch.Accuracy.TwoSided.Routing
