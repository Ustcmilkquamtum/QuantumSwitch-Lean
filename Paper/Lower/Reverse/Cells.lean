import Accuracy.Lower.Frame.Euclidean

/-!
# Matrix units on explicitly indexed tensor factors

A coordinate function assigns a basis value to each distinguished
factor. Everything else, including the final purifying register, is G.
Reindexing one coordinate gives the adjoint identity for matrix units.
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

abbrev Vec (S T G : Type) := ((S → T) × G) → ℂ

variable {S T G : Type} [DecidableEq S] [DecidableEq T] {i j : S}

def cell (i : S) (a b : T) : Module.End ℂ (Vec S T G) where
  toFun v z := if z.1 i = a then v (update z.1 i b,z.2) else 0
  map_add' v w := by
    funext z
    by_cases h : z.1 i = a <;> simp [h]
  map_smul' r v := by
    funext z
    by_cases h : z.1 i = a <;> simp [h]

theorem cell_apply (i : S) (a b : T) (v : Vec S T G) (z : (S → T) × G) :
    cell i a b v z = if z.1 i = a then v (update z.1 i b,z.2) else 0 := rfl

theorem cell_comm (h : i ≠ j) (a b c d : T) (v : Vec S T G) :
    cell i a b (cell j c d v) = cell j c d (cell i a b v) := by
  funext z
  by_cases ha : z.1 i = a <;> by_cases hc : z.1 j = c <;>
    simp [cell_apply, ha, hc, h, h.symm, Function.update_comm h]

theorem cell_mul (i : S) (a b c d : T) (v : Vec S T G) :
    cell i a b (cell i c d v) = if b = c then cell i a d v else 0 := by
  funext z
  by_cases h : b = c <;> simp [cell_apply, h]

private def shift (i : S) (σ : Equiv.Perm T) : Equiv.Perm (S → T) where
  toFun x := update x i (σ (x i))
  invFun x := update x i (σ.symm (x i))
  left_inv x := by simp
  right_inv x := by simp

variable [Fintype S] [Fintype T] [Fintype G]

omit [Fintype S] [Fintype G] in
theorem cell_sum (i : S) (v : Vec S T G) : ∑ a, cell i a a v = v := by
  funext z
  simp [Finset.sum_apply, cell_apply]

theorem cell_adjoint (i : S) (a b : T) (u v : Vec S T G) :
    overlap u (cell i a b v) = overlap (cell i b a u) v := by
  rw [overlap, overlap, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Fintype.sum_equiv (shift i (Equiv.swap a b)) _ _ fun x => ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  have hs : shift i (Equiv.swap a b) x = update x i (Equiv.swap a b (x i)) := rfl
  by_cases h : x i = a
  · simp only [cell_apply, hs, h, Equiv.swap_apply_left, update_self, ite_true, update_idem]
    rw [← h, update_eq_self]
  · have he : Equiv.swap a b (x i) ≠ b :=
      fun e => h ((Equiv.swap a b).injective (e.trans (Equiv.swap_apply_left _ _).symm))
    simp [cell_apply, hs, h, he]

end

end QuantumSwitch.Paper.Lower.Reverse
