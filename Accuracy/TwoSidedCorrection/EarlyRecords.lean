import Accuracy.TwoSidedCorrection.EarlyWires

/-!
# Separating the inaccessible records of early Choi copies

The record of the selected copy is kept at exactly the same position
in the private word as it had before the Bell contraction.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary
open scoped Kronecker

noncomputable section

abbrev Visible (n : ℕ) (T : Type) := Early n T Unit

def joinWords (ι T E : Type) : ((ι → T × T × Unit) × (ι → E)) ≃ (ι → T × T × E) where
  toFun p j := ((p.1 j).1,(p.1 j).2.1,p.2 j)
  invFun u := ((fun j => ((u j).1,(u j).2.1,())),fun j => (u j).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def joinInput (n : ℕ) (T E γ : Type) :
    ((Unit × Visible n T) × γ × Words n E) ≃ (γ × Early n T E) where
  toFun p := (p.2.1,joinWords _ T E (p.1.2,p.2.2))
  invFun p := (((),((joinWords _ T E).symm p.2).1),p.1,((joinWords _ T E).symm p.2).2)
  left_inv _ := rfl
  right_inv _ := rfl

def joinOutput (n : ℕ) (T E γ : Type) :
    ((Unit × Unit × Remainder n T Unit) × γ × Words n E) ≃
      (E × γ × Remainder n T E) where
  toFun p :=
    let a := p.1.2.2
    (p.2.2 a.1,p.2.1,⟨a.1,joinWords _ T E (a.2,others a.1 p.2.2)⟩)
  invFun p :=
    let a := p.2.2
    let w := (joinWords _ T E).symm a.2
    (((),(),⟨a.1,w.1⟩),p.2.1,fun j => if h : j = a.1 then p.1 else w.2 ⟨j,h⟩)
  left_inv := by
    rintro ⟨⟨_,_,⟨i,u⟩⟩,g,w⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    by_cases h : j = i <;> simp [h, joinWords, others]
  right_inv := by
    rintro ⟨e,g,⟨i,u⟩⟩
    refine Prod.ext (by simp) (Prod.ext rfl ?_)
    refine congrArg (Sigma.mk i) ?_
    funext j
    simp [joinWords, others, j.property]

def joinTarget (T : Type) {α β κ : Type} (e : (α × κ) ≃ β) :
    ((T × α) × κ) ≃ (T × β) :=
  (Equiv.prodAssoc T α κ).trans ((Equiv.refl T).prodCongr e)

variable {T E γ : Type} {n : ℕ}

theorem others_join (i : Fin n) (v : Visible n T)
    (u : {j : Fin n // j ≠ i} → T × T × Unit) (w z : Words n E) :
    others i (joinWords _ T E (v,w)) = joinWords _ T E (u,others i z) ↔
      others i v = u ∧ others i w = others i z := by
  change joinWords _ T E (others i v,others i w) = _ ↔ _
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

theorem private_iff (i : Fin n) (w z : Words n E) :
    others i w = others i z ∧ z i = w i ↔ z = w := by
  constructor
  · rintro ⟨h,h'⟩
    funext j
    by_cases hj : j = i
    · rwa [hj]
    · exact (congrFun h ⟨j,hj⟩).symm
  · rintro rfl
    exact ⟨rfl,rfl⟩

end

end QuantumSwitch.Accuracy.TwoSided.Program
