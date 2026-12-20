import Paper.Lower.Reverse.Cells

/-!
# Layout of the reference, the private input records and the Bell halves
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

/-- Left coordinates are R and Xₛ. Right coordinates are T and Yₛ. -/
abbrev Site (n : ℕ) := Option (Fin n) ⊕ Option (Fin n)
abbrev Wave (n : ℕ) (T G : Type) := Vec (Site n) T G

variable {n : ℕ}

def ref : Site n := .inl none
def target : Site n := .inr none
def stored (s : Fin n) : Site n := .inl (some s)
def half (s : Fin n) : Site n := .inr (some s)

variable {T X L : Register} (c : Comb T X (L.tensor T) n)

abbrev History := Space c (T × T) T → ℂ
abbrev Output := Wave n T (c.env × L)

def layout : Space c (T × T) T ≃ ((Site n → T) × c.env × L) where
  toFun z := (Sum.elim (fun
    | none => z.1
    | some s => (z.2.1 s).1) (fun
    | none => z.2.2.2.2
    | some s => (z.2.1 s).2),z.2.2.1,z.2.2.2.1)
  invFun z := (z.1 ref,fun s => (z.1 (stored s),z.1 (half s)),z.2.1,z.2.2,z.1 target)
  left_inv _ := rfl
  right_inv _ := by
    refine Prod.ext ?_ rfl
    funext s
    rcases s with (_ | s) | (_ | s) <;> rfl

def pack : History c ≃ₗ[ℂ] Output c where
  toFun v := v ∘ (layout c).symm
  invFun w := w ∘ (layout c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by funext z; simp
  right_inv w := by funext z; simp

theorem pack_apply (v : History c) (y : Site n → T) (g : c.env × L) :
    pack c v (y,g) =
      v (y ref,fun s => (y (stored s),y (half s)),g.1,g.2,y target) := rfl

@[simp] theorem pack_overlap (u v : History c) :
    overlap (pack c u) (pack c v) = overlap u v :=
  Equiv.sum_comp (layout c).symm (fun z => conj (u z) * v z)

@[simp] theorem pack_weight (u : History c) : weight (pack c u) = weight u :=
  Equiv.sum_comp (layout c).symm (fun z => ‖u z‖ ^ 2)

@[simp] theorem unpack_weight (v : Output c) : weight ((pack c).symm v) = weight v := by
  rw [← pack_weight c, LinearEquiv.apply_symm_apply]

end

end QuantumSwitch.Paper.Lower.Reverse
