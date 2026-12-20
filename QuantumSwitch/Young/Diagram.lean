import QuantumSwitch.Young.Words

/-!
# Constructing the diagram of a joint weight

On each diagonal the boxes occur from northwest to southeast. Counting
the earlier entries on that diagonal therefore determines the cell
without making any choices.
-/

noncomputable section
namespace QuantumSwitch.Young

variable {n : ℕ} {z : Fin n → ℤ} {i j : Fin n} {k : ℕ}

def content (p : ℕ × ℕ) : ℤ := (p.2 : ℤ) - p.1

def cell (z : Fin n → ℤ) (i : Fin n) : ℕ × ℕ :=
  ((-z i).toNat + index z i, (z i).toNat + index z i)

@[simp] theorem content_cell (z : Fin n → ℤ) (i : Fin n) : content (cell z i) = z i := by
  unfold content cell
  dsimp
  omega

@[simp] theorem min_cell (z : Fin n → ℤ) (i : Fin n) :
    min (cell z i).1 (cell z i).2 = index z i := by
  unfold cell
  dsimp
  omega

theorem cell_injective (z : Fin n → ℤ) : Function.Injective (cell z) := by
  intro i j h
  apply index_inj (show z i = z j by rw [← content_cell z i, h, content_cell])
  rw [← min_cell, h, min_cell]

theorem cell_eq (p : ℕ × ℕ) :
    cell z i = p ↔ z i = content p ∧ index z i = min p.1 p.2 := by
  constructor
  · rintro rfl
    simp
  rintro ⟨he,hi⟩
  unfold content at he
  exact Prod.ext (by simp only [cell]; omega) (by simp only [cell]; omega)

theorem earlier_cell {p : ℕ × ℕ} :
    (∃ i : Fin n, i.val < k ∧ cell z i = p) ↔ min p.1 p.2 < count z k (content p) := by
  constructor
  · rintro ⟨i,hi,h⟩
    obtain ⟨he,hj⟩ := (cell_eq p).mp h
    rw [← hj, index, he]
    exact count_lt hi he
  intro h
  obtain ⟨i,hi,he,hi'⟩ := locate h
  exact ⟨i,hi,(cell_eq p).mpr ⟨he,hi'⟩⟩

/-- Just before the next entry of content a, both adjacent diagonals have
enough entries to support the new box. -/
theorem Admissible.near (h : Admissible z) (j : Fin n) :
    index z j + (if 0 < z j then 1 else 0) ≤ count z j.val (z j - 1) ∧
    index z j + (if z j < 0 then 1 else 0) ≤ count z j.val (z j + 1) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases h0 : index z j = 0
    · rw [h0, zero_add, zero_add]
      constructor
      · split
        · rename_i hj
          obtain ⟨i,hi,hi'⟩ := h.pos (le_refl (z j)) hj
          exact Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (count_lt hi hi'))
        · exact Nat.zero_le _
      · split
        · rename_i hj
          obtain ⟨i,hi,hi'⟩ := h.neg (le_refl (z j)) hj
          exact Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (count_lt hi hi'))
        · exact Nat.zero_le _
    have ht : index z j - 1 < count z j.val (z j) := by
      change index z j - 1 < index z j
      omega
    obtain ⟨i,hi,he,hi'⟩ := locate ht
    have hs (a : ℤ) (ha : a - z i = 1 ∨ a - z i = -1) :
        count z i.val a < count z j.val a := by
      obtain ⟨l,hl,hl',hle⟩ := h.between i j hi he a ha
      exact (count_mono z a hl.le).trans_lt (count_lt hl' hle)
    have hn := ih i hi
    have h₁ := hs (z j - 1) (by omega)
    have h₂ := hs (z j + 1) (by omega)
    rw [he] at hn
    omega

theorem Admissible.left (h : Admissible z) (hj : 0 < (cell z j).2) :
    ∃ i < j, cell z i = ((cell z j).1, (cell z j).2 - 1) := by
  apply earlier_cell.mpr
  have hc : content ((cell z j).1, (cell z j).2 - 1) = z j - 1 := by
    rw [← content_cell z j]
    simp only [content]
    omega
  rw [hc]
  have hn := (h.near j).1
  simp only [cell] at hj ⊢
  split_ifs at hn <;> omega

theorem Admissible.above (h : Admissible z) (hj : 0 < (cell z j).1) :
    ∃ i < j, cell z i = ((cell z j).1 - 1, (cell z j).2) := by
  apply earlier_cell.mpr
  have hc : content ((cell z j).1 - 1, (cell z j).2) = z j + 1 := by
    rw [← content_cell z j]
    simp only [content]
    omega
  rw [hc]
  have hn := (h.near j).2
  simp only [cell] at hj ⊢
  split_ifs at hn <;> omega

theorem Admissible.down (h : Admissible z) {p : ℕ × ℕ} (hp : p ≤ cell z j) :
    ∃ i ≤ j, cell z i = p := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases hp with ⟨h₁,h₂⟩
    by_cases h₃ : p.1 < (cell z j).1
    · obtain ⟨i,hi,he⟩ := h.above (by omega : 0 < (cell z j).1)
      obtain ⟨l,hl,hl'⟩ := ih i hi (by rw [he]; exact ⟨by dsimp; omega,h₂⟩)
      exact ⟨l,hl.trans hi.le,hl'⟩
    by_cases h₄ : p.2 < (cell z j).2
    · obtain ⟨i,hi,he⟩ := h.left (by omega : 0 < (cell z j).2)
      obtain ⟨l,hl,hl'⟩ := ih i hi (by rw [he]; exact ⟨h₁,by dsimp; omega⟩)
      exact ⟨l,hl.trans hi.le,hl'⟩
    exact ⟨j,le_rfl,Prod.ext (by omega) (by omega)⟩

def Admissible.initial (h : Admissible z) (k : ℕ) : YoungDiagram where
  cells := (Finset.univ.filter fun i : Fin n => i.val < k).image (cell z)
  isLowerSet := by
    intro a b hab hb
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hb ⊢
    obtain ⟨j,hj,rfl⟩ := hb
    obtain ⟨i,hi,he⟩ := h.down hab
    exact ⟨i,by omega,he⟩

theorem Admissible.mem_initial (h : Admissible z) (p : ℕ × ℕ) :
    p ∈ h.initial k ↔ ∃ i : Fin n, i.val < k ∧ cell z i = p := by
  rw [← YoungDiagram.mem_cells]
  simp only [initial, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]

def Admissible.shape (h : Admissible z) : YoungDiagram := h.initial n

theorem Admissible.shape_cells (h : Admissible z) :
    h.shape.cells = Finset.univ.image (cell z) := by
  simp [shape, initial]

theorem Admissible.shape_size (h : Admissible z) : h.shape.cells.card = n := by
  rw [h.shape_cells, Finset.card_image_of_injective _ (cell_injective z)]
  simp

theorem Admissible.mem_shape (h : Admissible z) (p : ℕ × ℕ) :
    p ∈ h.shape ↔ min p.1 p.2 < count z n (content p) :=
  (h.mem_initial p).trans earlier_cell

theorem Admissible.cell_mem (h : Admissible z) (i : Fin n) : cell z i ∈ h.shape :=
  (h.mem_initial _).mpr ⟨i,i.isLt,rfl⟩

theorem Admissible.shape_perm (h : Admissible z) {σ : Equiv.Perm (Fin n)}
    (h' : Admissible (z ∘ σ)) : h'.shape = h.shape := by
  have hc (a : ℤ) : count (z ∘ σ) n a = count z n a := by
    unfold count
    exact Finset.card_equiv σ (fun i => by simp)
  apply SetLike.ext
  intro p
  rw [h'.mem_shape, h.mem_shape, hc]

theorem Admissible.initial_step (h : Admissible z) (i : Fin n) :
    (h.initial (i.val + 1)).cells = insert (cell z i) (h.initial i.val).cells := by
  ext p
  rw [Finset.mem_insert, YoungDiagram.mem_cells, YoungDiagram.mem_cells, h.mem_initial,
    h.mem_initial]
  constructor
  · rintro ⟨j,hj,rfl⟩
    by_cases hj' : j = i
    · exact .inl (by rw [hj'])
    exact .inr ⟨j,by omega,rfl⟩
  rintro (rfl|⟨j,hj,rfl⟩)
  · exact ⟨i,by omega,rfl⟩
  · exact ⟨j,by omega,rfl⟩

theorem Admissible.cell_new (h : Admissible z) (i : Fin n) :
    cell z i ∉ h.initial i.val := by
  rw [h.mem_initial]
  rintro ⟨j,hj,he⟩
  exact (show j ≠ i by omega) (cell_injective z he)

theorem Admissible.content_bounds (h : Admissible z) (j : Fin n) :
    -((h.initial j.val).colLen 0 : ℤ) ≤ z j ∧ z j ≤ ((h.initial j.val).rowLen 0 : ℤ) := by
  have hh (i : Fin n) (hi : i < j) : cell z i ∈ h.initial j.val :=
    (h.mem_initial _).mpr ⟨i,hi,rfl⟩
  constructor
  · by_cases hz : 0 < (cell z j).1
    · obtain ⟨i,hi,he⟩ := h.above hz
      have ha := hh i hi
      rw [he] at ha
      have hb := YoungDiagram.mem_iff_lt_colLen.mp
        ((h.initial j.val).up_left_mem le_rfl (Nat.zero_le _) ha)
      have hc := content_cell z j
      unfold content at hc
      omega
    · have hc := content_cell z j
      unfold content at hc
      omega
  · by_cases hz : 0 < (cell z j).2
    · obtain ⟨i,hi,he⟩ := h.left hz
      have ha := hh i hi
      rw [he] at ha
      have hb := YoungDiagram.mem_iff_lt_rowLen.mp
        ((h.initial j.val).up_left_mem (Nat.zero_le _) le_rfl ha)
      have hc := content_cell z j
      unfold content at hc
      omega
    · have hc := content_cell z j
      unfold content at hc
      omega

theorem Admissible.weight_bounds (h : Admissible z) (i : Fin n) :
    1 - (h.shape.colLen 0 : ℤ) ≤ z i ∧ z i ≤ (h.shape.rowLen 0 : ℤ) - 1 := by
  have hc := content_cell z i
  have hr := YoungDiagram.mem_iff_lt_rowLen.mp
    (h.shape.up_left_mem (Nat.zero_le _) le_rfl (h.cell_mem i))
  have hl := YoungDiagram.mem_iff_lt_colLen.mp
    (h.shape.up_left_mem le_rfl (Nat.zero_le _) (h.cell_mem i))
  unfold content at hc
  omega

end QuantumSwitch.Young
