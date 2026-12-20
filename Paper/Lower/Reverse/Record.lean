import Paper.Lower.Reverse.Sites
import Paper.Lower.Reverse.Replacement

/-!
# How each private matrix unit acts on the purified circuit
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

open QIT Matrix

variable {n : ℕ} {T X L : Register}

private theorem lines_edit (c : Comb T X (L.tensor T) n)
    (A : Family T (T × T) n) (s : Fin n) (h : Fin n → T × T) (k : c.env)
    (p : T × T → Prop) [DecidablePred p] (f : T × T → T × T) :
    lines c (update A s (fun e => if p e then A s (f e) else 0)) h k =
      if p (h s) then lines c A (update h s (f (h s))) k else 0 := by
  let U j := A j (h j)
  have hx : (fun j => update A s (fun e => if p e then A s (f e) else 0) j (h j)) =
      update U s (if p (h s) then A s (f (h s)) else 0) := by
    funext j
    by_cases hj : j = s <;> simp [hj, U]
  have hy (i : T × T) : (fun j => A j (update h s i j)) = update U s (A s i) := by
    funext j
    by_cases hj : j = s <;> simp [hj, U]
  simp only [lines, hx, hy]
  split
  · rfl
  · exact map_zero (slotMap c U s k)

variable (c : Comb T X (L.tensor T) n) (A : Family T (T × T) n)
  (r : T) (x : X) (s : Fin n) (a b : T)

theorem ref_atom :
    cell ref a b (pack c (atom c A r x)) =
      if r = b then pack c (atom c A a x) else 0 := by
  funext ⟨y,g⟩
  by_cases hr : r = b <;> by_cases hy : y ref = a <;>
    simp [cell_apply, pack_apply, atom, hr, hy, eq_comm (a := a),
      update_of_ne (show target ≠ ref (n := n) by simp [ref,target]),
      show ∀ j : Fin n, update y ref b (stored j) = y (stored j) by simp [ref,stored],
      show ∀ j : Fin n, update y ref b (half j) = y (half j) by simp [ref,half]]

theorem stored_atom :
    cell (stored s) a b (pack c (atom c A r x)) =
      pack c (atom c (update A s (storeCell a b (A s))) r x) := by
  funext ⟨y,g⟩
  let h := fun j => (y (stored j),y (half j))
  have he : (fun j => (update y (stored s) b (stored j),update y (stored s) b (half j))) =
      update h s (b,y (half s)) := by
    funext j
    by_cases hj : j = s <;> simp [hj, h, stored, half]
  have hl := lines_edit c A s h g.1 (fun e => e.1 = a) (fun e => (b,e.2))
  change lines c (update A s (storeCell a b (A s))) h g.1 =
    if y (stored s) = a then lines c A (update h s (b,y (half s))) g.1 else 0 at hl
  simp only [cell_apply, pack_apply, atom, he, update_of_ne (show ref ≠ stored s by
    simp [ref, stored]), update_of_ne (show target ≠ stored s by simp [target, stored])]
  by_cases hr : r = y ref <;> by_cases hy : y (stored s) = a <;>
    simp [hr, hy, show (fun j => (y (stored j),y (half j))) = h from rfl, hl]

theorem half_atom :
    cell (half s) a b (pack c (atom c A r x)) =
      pack c (atom c (update A s (halfCell a b (A s))) r x) := by
  funext ⟨y,g⟩
  let h := fun j => (y (stored j),y (half j))
  have he : (fun j => (update y (half s) b (stored j),update y (half s) b (half j))) =
      update h s (y (stored s),b) := by
    funext j
    by_cases hj : j = s <;> simp [hj, h, stored, half]
  have hl := lines_edit c A s h g.1 (fun e => e.2 = a) (fun e => (e.1,b))
  change lines c (update A s (halfCell a b (A s))) h g.1 =
    if y (half s) = a then lines c A (update h s (y (stored s),b)) g.1 else 0 at hl
  simp only [cell_apply, pack_apply, atom, he, update_of_ne (show ref ≠ half s by
    simp [ref, half]), update_of_ne (show target ≠ half s by simp [target, half])]
  by_cases hr : r = y ref <;> by_cases hy : y (half s) = a <;>
    simp [hr, hy, show (fun j => (y (stored j),y (half j))) = h from rfl, hl]

end

end QuantumSwitch.Paper.Lower.Reverse
