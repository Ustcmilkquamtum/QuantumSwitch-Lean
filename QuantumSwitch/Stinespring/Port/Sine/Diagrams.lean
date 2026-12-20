import QuantumSwitch.Stinespring.Port.Sine.Overlap
import QuantumSwitch.Young.Shapes
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Row intervals and finite diagrams

The zero endpoints are included. They can give equal neighbouring row
lengths or a last row of length zero, but still define valid diagrams.
The entire family has at most d(d+1)L/2 boxes.
-/

namespace QuantumSwitch.Port.Sine

open Young Finset

noncomputable section

variable {d L : ℕ}

def len (y : Config d L) (i : Fin d) := (d - (i.val + 1)) * L + (y i).val

theorem len_le (y : Config d L) (i : Fin d) : len y i ≤ (d - i.val) * L := by
  rw [show d - i.val = d - (i.val + 1) + 1 by omega, Nat.succ_mul, len]
  exact Nat.add_le_add_left (Nat.le_of_lt_succ (y i).isLt) _

theorem sorted (y : Config d L) : Antitone (len y) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl|hlt
  · exact le_rfl
  exact (len_le y j).trans ((Nat.mul_le_mul_right L
    (show d - j.val ≤ d - (i.val+1) by omega)).trans (Nat.le_add_right _ _))

private theorem sorted_list (y : Config d L) : (List.ofFn (len y)).SortedGE := by
  rw [List.sortedGE_iff_antitone_get]
  intro i j hij
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  exact sorted y (show (⟨i.val,_⟩ : Fin d) ≤ ⟨j.val,_⟩ from hij)

def shape (y : Config d L) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn (len y)) (sorted_list y)

theorem row (y : Config d L) (i : Fin d) :
    (shape y).rowLen i.val = len y i := by
  let k : Fin (List.ofFn (len y)).length := ⟨i.val, by simp⟩
  have h := YoungDiagram.rowLen_ofRowLens (hw := sorted_list y) k
  simpa only [Fin.getElem_fin, List.getElem_ofFn, k, shape] using h

theorem height_le (y : Config d L) : (shape y).colLen 0 ≤ d := by
  by_contra! h
  have hm := YoungDiagram.mem_iff_lt_colLen.mpr h
  simp [shape, YoungDiagram.mem_ofRowLens] at hm

theorem injective_shape : Function.Injective (shape (d := d) (L := L)) := by
  intro x y h
  funext i
  apply Fin.ext
  have hr : len x i = len y i := by rw [← row, ← row, h]
  exact Nat.add_left_cancel hr

private def boxes (y : Config d L) :
    ↥(shape y).cells ≃ (Σ i : Fin d, Fin (len y i)) where
  toFun p :=
    let i : Fin d := ⟨p.val.1, (YoungDiagram.mem_iff_lt_colLen.mp p.property).trans_le
      (((shape y).colLen_anti 0 p.val.2 (Nat.zero_le _)).trans (height_le y))⟩
    ⟨i, p.val.2, by rw [← row]; exact YoungDiagram.mem_iff_lt_rowLen.mp p.property⟩
  invFun q := ⟨(q.1.val,q.2.val), YoungDiagram.mem_iff_lt_rowLen.mpr (by
    rw [row]
    exact q.2.isLt)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem size (y : Config d L) : (shape y).card = ∑ i, len y i := by
  simpa only [YoungDiagram.card, Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin] using
    Fintype.card_congr (boxes y)

def budget (d L : ℕ) := d * (d+1) / 2 * L

theorem size_le (y : Config d L) : (shape y).card ≤ budget d L := by
  rw [size]
  apply le_trans (Finset.sum_le_sum (fun i _ => len_le y i))
  rw [← Finset.sum_mul, budget]
  apply le_of_eq
  congr 1
  calc
    _ = ∑ i : Fin d, (i.val + 1) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ ?_
      intro i
      rw [Fin.revPerm_apply, Fin.val_rev]
      omega
    _ = ∑ i ∈ range d, (i + 1) := Fin.sum_univ_eq_sum_range _ _
    _ = ∑ i ∈ range (d+1), i := by rw [Finset.sum_range_succ']; simp
    _ = _ := by rw [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

theorem size_pos (hd : 0 < d) {y : Config d L} (h : amp y ≠ 0) : 0 < (shape y).card := by
  rw [size]
  let i : Fin d := ⟨0,hd⟩
  have hi : (y i).val ≠ 0 := fun hz => amp_nonzero h i (Fin.ext hz)
  exact lt_of_lt_of_le (by unfold len; omega) (Finset.single_le_sum
    (f := len y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

end

end QuantumSwitch.Port.Sine
