import Accuracy.TwoSidedCorrection.ReceiverKraus

/-!
# The same environment reindexing for both control values

The permutation is defined on discarded registers alone. Its inverse
puts the selected Kraus index back into the word at the retained label.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix QIT Auxiliary Program Ports Wires
open scoped Kronecker

noncomputable section

abbrev Residue (k n : ℕ) (T E : Type) := Unused k T T × FinalSpare n T E

def expose (k n : ℕ) (T E : Type) :
    (Fin 2 × Output k n T E) ≃ ((Fin 2 × T) × Residue k n T E) where
  toFun p := ((p.1,p.2.1.1),p.2.1.2,p.2.2)
  invFun p := (p.1.1,(p.1.2,p.2.1),p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev PhysicalIndex (k n : ℕ) (T A E : Type) :=
  (Words n E × Words (k+1) A) × Residue k n T E

def align (k n : ℕ) (T A E : Type) :
    PhysicalIndex k n T A E ≃ (Hidden k n T A E × A × E) where
  toFun p :=
    let a := extract A p.2.1.1.1 p.1.2
    let h := joinWords _ T E (p.2.2.2,p.1.1)
    (((p.2.1.1,wordPair p.2.1.2 a.2),p.2.2.1.2,h),a.1,p.2.2.1.1)
  invFun p :=
    let w := p.1.1.2
    let a := (extract A p.1.1.1.1).symm (p.2.1,fun j => (w j).2)
    let h := (joinWords _ T E).symm p.1.2.2
    ((h.2,a),(p.1.1.1,fun j => (w j).1),(p.2.2,p.1.2.1),h.1)
  left_inv := by
    rintro ⟨⟨e,a⟩,⟨l,u⟩,⟨j,v⟩,w⟩
    exact Prod.ext (Prod.ext rfl ((extract A l.1).symm_apply_apply a)) rfl
  right_inv := by
    rintro ⟨⟨⟨l,u⟩,v,w⟩,i,j⟩
    dsimp only
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl

variable {k n : ℕ} {T A E : Type}

theorem align_entry (p : PhysicalIndex k n T A E) (x : T) (c : Fin 2) :
    let q := align k n T A E p
    collect k n T A E ((c,(x,q.2.1),q.2.2),q.1) =
      (c,jointRow p.1.2 p.1.1 ((x,p.2.1),p.2.2)) := rfl

end

end QuantumSwitch.Accuracy.TwoSided.Routing
