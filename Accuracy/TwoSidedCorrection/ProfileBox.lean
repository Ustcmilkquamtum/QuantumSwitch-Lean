import Accuracy.TwoSidedCorrection.PortDimension
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The separated row intervals of the sine profile

The finite box of independent coordinates parametrizes Young diagrams
bijectively. Its one-box successors still have d removable rows.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Profile

open Young YoungDiagram Finset Ports

noncomputable section

variable {d L i k : ℕ} {ν : YoungDiagram}

abbrev Site (L : ℕ) := ↥(Icc 1 L)
abbrev Box (d L : ℕ) := Fin d → Site L

def offset (d L i : ℕ) := 4 * (d - 1 - i) * L

structure InBox (d L : ℕ) (ν : YoungDiagram) : Prop where
  height : ν.colLen 0 ≤ d
  bound : ∀ i ∈ range d, offset d L i < ν.rowLen i ∧ ν.rowLen i ≤ offset d L i + L

theorem offset_gap (hk : k < d) (hi : i < k) :
    offset d L i = offset d L k + 4 * (k - i) * L := by
  unfold offset
  rw [show d - 1 - i = d - 1 - k + (k-i) by omega, Nat.mul_add, Nat.add_mul]

theorem offset_step (hi : i+1 < d) :
    offset d L i = offset d L (i+1) + 4 * L := by
  rw [offset_gap hi (Nat.lt_succ_self _), Nat.add_sub_cancel_left, Nat.mul_one]

theorem offset_separation (hk : k < d) (hi : i < k) :
    offset d L k + 4 * L ≤ offset d L i := by
  rw [offset_gap hk hi]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

theorem full_of_near (hL : 0 < L) (hh : ν.colLen 0 ≤ d)
    (hb : ∀ i ∈ range d, offset d L i < ν.rowLen i ∧ ν.rowLen i ≤ offset d L i + L + 1) :
    Full d ν := by
  refine ⟨hh, fun i hi => ?_⟩
  unfold Down
  have ha := (hb i hi).1
  by_cases he : i+1 < d
  · have ht := (hb (i+1) (mem_range.mpr he)).2
    rw [offset_step he] at ha
    omega
  rw [row_zero (by omega)]
  omega

theorem InBox.full (h : InBox d L ν) (hL : 0 < L) : Full d ν :=
  full_of_near hL h.height fun i hi =>
    ⟨(h.bound i hi).1, (h.bound i hi).2.trans (Nat.le_succ _)⟩

theorem InBox.up (h : InBox d L ν) (hL : 0 < L) (hi : i ∈ range d) : Up ν i := by
  cases i with
  | zero => trivial
  | succ i => exact (h.full hL).removable i (mem_range.mpr (by have := mem_range.mp hi; omega))

theorem InBox.grown (h : InBox d L ν) (hL : 0 < L) (hi : i ∈ range d) :
    Full d (grow ν i) := by
  have ha := add_grow (h.up hL hi)
  refine full_of_near hL (by rw [ha.height]; exact max_le h.height (mem_range.mp hi)) ?_
  intro k hk
  have hh := h.bound k hk
  rw [ha.row]
  split <;> omega

def lengthAt (j : Box d L) (i : Fin d) := offset d L i + (j i).val

theorem length_anti (j : Box d L) : Antitone (lengthAt j) := by
  intro i k hik
  rcases hik.eq_or_lt with rfl|hi
  · exact le_rfl
  have hk := (mem_Icc.mp (j k).property).2
  have hh := offset_separation (L := L) k.isLt hi
  unfold lengthAt
  omega

def diagram (j : Box d L) : YoungDiagram :=
  ofRowLens (List.ofFn (lengthAt j)) (length_anti j).sortedGE_ofFn

theorem diagram_row (j : Box d L) (i : Fin d) :
    (diagram j).rowLen i = lengthAt j i := by
  let q : Fin (List.ofFn (lengthAt j)).length := ⟨i, by simp⟩
  simpa [diagram, q] using
    (rowLen_ofRowLens (hw := (length_anti j).sortedGE_ofFn) q)

theorem in_box (j : Box d L) : InBox d L (diagram j) := by
  constructor
  · have hp : ∀ x ∈ List.ofFn (lengthAt j), 0 < x := by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact Nat.add_pos_right _ (mem_Icc.mp (j i).property).1
    have he := rowLens_length_ofRowLens (hw := (length_anti j).sortedGE_ofFn) hp
    rw [length_rowLens, List.length_ofFn] at he
    exact he.le
  intro i hi
  let k : Fin d := ⟨i, mem_range.mp hi⟩
  have he := diagram_row j k
  have hb := mem_Icc.mp (j k).property
  change offset d L k < (diagram j).rowLen k ∧ _ ≤ offset d L k + L
  rw [he, lengthAt]
  omega

theorem diagram_injective : Function.Injective (diagram (d := d) (L := L)) := by
  intro j k he
  funext i
  apply Subtype.ext
  have ht := congrArg (fun ν : YoungDiagram => ν.rowLen i) he
  simp only [diagram_row, lengthAt, Nat.add_right_inj] at ht
  exact ht

theorem InBox.exists_diagram (h : InBox d L ν) : ∃ j : Box d L, diagram j = ν := by
  let j : Box d L := fun i =>
    ⟨ν.rowLen i - offset d L i, mem_Icc.mpr (by
      have := h.bound i (mem_range.mpr i.isLt)
      omega)⟩
  have he (i : ℕ) : (diagram j).rowLen i = ν.rowLen i := by
    by_cases hi : i < d
    · let k : Fin d := ⟨i,hi⟩
      change (diagram j).rowLen k = ν.rowLen k
      rw [diagram_row, lengthAt]
      exact Nat.add_sub_of_le (h.bound k (mem_range.mpr hi)).1.le
    rw [row_zero ((in_box j).height.trans (le_of_not_gt hi)),
      row_zero (h.height.trans (le_of_not_gt hi))]
  refine ⟨j, YoungDiagram.ext ?_⟩
  ext ⟨i,k⟩
  simp only [mem_cells, mem_iff_lt_rowLen, he]

theorem offset_sum (d L : ℕ) :
    ∑ i ∈ range d, offset d L i = 2 * d * (d - 1) * L := by
  have hr : ∑ i ∈ range d, (d - 1 - i) = ∑ i ∈ range d, i :=
    sum_range_reflect (fun i => i) d
  rw [show (∑ i ∈ range d, offset d L i) = 4 * (∑ i ∈ range d, (d-1-i)) * L by
    simp only [offset, Finset.mul_sum, Finset.sum_mul], hr,
    ← show 2 * (d * (d-1)) = 2 * d * (d-1) by ring, ← sum_range_id_mul_two]
  ring

theorem InBox.size (h : InBox d L ν) (hL : 0 < L) :
    d ^ 2 ≤ ν.card ∧ ν.card ≤ (2*d^2 - d) * L := by
  have hl := sum_le_sum (s := range d) (fun i hi =>
    (show offset d L i + 1 ≤ ν.rowLen i from (h.bound i hi).1))
  have hu := sum_le_sum (s := range d) (fun i hi => (h.bound i hi).2)
  rw [sum_rows h.height, sum_add_distrib, offset_sum, sum_const, card_range, smul_eq_mul,
    mul_one] at hl
  rw [sum_rows h.height, sum_add_distrib, offset_sum, sum_const, card_range, smul_eq_mul] at hu
  cases d with
  | zero => simpa using And.intro (Nat.zero_le ν.card) hu
  | succ d =>
    rw [Nat.add_sub_cancel] at hl hu
    constructor
    · have he := Nat.le_mul_of_pos_right (2 * (d+1) * d) hL
      nlinarith
    refine hu.trans ?_
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    rw [Nat.le_sub_iff_add_le (by nlinarith : d+1 ≤ 2*(d+1)^2)]
    nlinarith

end

end QuantumSwitch.Accuracy.TwoSided.Profile
