import QuantumSwitch.Young.Shapes

/-! # Indexing the upper and lower neighbours of a diagram by rows -/

open Finset YoungDiagram
open scoped Classical
noncomputable section
namespace QuantumSwitch.Young

variable {μ ν : YoungDiagram} {i j k d : ℕ}

theorem row_pos : 0 < μ.rowLen i ↔ i < μ.colLen 0 :=
  mem_iff_lt_rowLen.symm.trans mem_iff_lt_colLen

theorem row_zero (h : μ.colLen 0 ≤ i) : μ.rowLen i = 0 :=
  Nat.eq_zero_of_not_pos (fun hp => h.not_gt (row_pos.mp hp))

def Down (μ : YoungDiagram) (i : ℕ) : Prop := μ.rowLen (i+1) < μ.rowLen i

def Up (μ : YoungDiagram) : ℕ → Prop
  | 0 => True
  | i+1 => Down μ i

theorem Down.lt (hi : Down μ i) : i < μ.colLen 0 :=
  row_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hi)

theorem Up.le (hi : Up μ i) : i ≤ μ.colLen 0 := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact (Down.lt hi)

theorem Up.above (hi : Up μ i) (hj : j < i) : μ.rowLen i < μ.rowLen j := by
  cases i with
  | zero => omega
  | succ i => exact lt_of_lt_of_le (show Down μ i from hi) (μ.rowLen_anti j i (by omega))

def higher (μ : YoungDiagram) (d : ℕ) : Finset ℕ :=
  (range (d+1)).filter (Up μ)

def lower (μ : YoungDiagram) (d : ℕ) : Finset ℕ :=
  (range d).filter (Down μ)

theorem mem_higher (h : μ.colLen 0 ≤ d) : i ∈ higher μ d ↔ Up μ i := by
  rw [higher, mem_filter, mem_range]
  exact and_iff_right_of_imp (fun hi => by have := hi.le; omega)

theorem mem_lower (h : μ.colLen 0 ≤ d) : i ∈ lower μ d ↔ Down μ i := by
  rw [lower, mem_filter, mem_range]
  exact and_iff_right_of_imp (fun hi => hi.lt.trans_le h)

theorem corner_card (h : μ.colLen 0 ≤ d) :
    (higher μ d).card = (lower μ d).card + 1 := by
  have he : higher μ d = insert 0 ((lower μ d).image Nat.succ) := by
    ext i
    cases i with
    | zero => simp [mem_higher h,Up]
    | succ i => simp [mem_higher h,Up, mem_lower h]
  rw [he,card_insert_of_notMem (by simp),card_image_of_injective _ Nat.succ_injective]

def Up.grow (hi : Up μ i) : YoungDiagram where
  cells := insert (i,μ.rowLen i) μ.cells
  isLowerSet := by
    rintro ⟨a,b⟩ ⟨k,l⟩ hle hm
    change (a,b) ∈ insert (i,μ.rowLen i) μ.cells at hm
    change (k,l) ∈ insert (i,μ.rowLen i) μ.cells
    rcases mem_insert.mp hm with he|he
    · obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      subst a b
      obtain ⟨ha,hb⟩ := Prod.mk_le_mk.mp hle
      rw [mem_insert, mem_cells, mem_iff_lt_rowLen]
      rcases ha.eq_or_lt with rfl|hk
      · rcases hb.eq_or_lt with rfl|hl
        · exact Or.inl rfl
        exact Or.inr hl
      exact Or.inr (hb.trans_lt (hi.above hk))
    exact mem_insert_of_mem (μ.isLowerSet hle he)

theorem Up.adds (hi : Up μ i) : Adds μ hi.grow (i,μ.rowLen i) :=
  ⟨by simp [mem_iff_lt_rowLen], rfl⟩

def Down.shrink (hi : Down μ i) : YoungDiagram where
  cells := μ.cells.erase (i, μ.rowLen i - 1)
  isLowerSet := by
    rintro ⟨a,b⟩ ⟨k,l⟩ hle hm
    obtain ⟨hne,hmem⟩ := mem_erase.mp hm
    refine mem_erase.mpr ⟨?_, μ.isLowerSet hle hmem⟩
    intro he
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    subst k l
    obtain ⟨ha,hb⟩ := Prod.mk_le_mk.mp hle
    rw [mem_cells, mem_iff_lt_rowLen] at hmem
    unfold Down at hi
    rcases ha.eq_or_lt with rfl|hk
    · exact hne (Prod.ext rfl (by change b = μ.rowLen _ - 1; omega))
    have := μ.rowLen_anti (i+1) a hk
    omega

theorem Down.adds (hi : Down μ i) : Adds hi.shrink μ (i,μ.rowLen i - 1) := by
  refine ⟨notMem_erase _ _,(insert_erase ?_).symm⟩
  rw [mem_cells, mem_iff_lt_rowLen]
  unfold Down at hi
  omega

theorem Adds.row (h : Adds μ ν (i,j)) (k : ℕ) :
    ν.rowLen k = μ.rowLen k + if k = i then 1 else 0 := by
  classical
  rw [rowLen_eq_card, rowLen_eq_card, YoungDiagram.row, YoungDiagram.row, h.2,
    filter_insert]
  by_cases he : k = i
  · subst k
    simp only [ite_true]
    rw [card_insert_of_notMem (by simp [h.1])]
  simp [he, Ne.symm he]

theorem Adds.column (h : Adds μ ν (i,j)) : j = μ.rowLen i := by
  have hl := mem_iff_lt_rowLen.mp h.cell
  have hr := h.1
  rw [mem_iff_lt_rowLen] at hr
  rw [h.row, ite_eq_left rfl] at hl
  omega

theorem Adds.up (h : Adds μ ν (i,j)) : Up μ i := by
  cases i with
  | zero => trivial
  | succ i =>
    have he := ν.rowLen_anti i (i+1) (by omega)
    rw [h.row, h.row, ite_eq_left rfl, ite_eq_right (by omega)] at he
    exact (show Down μ i from by unfold Down; omega)

theorem Adds.down (h : Adds μ ν (i,j)) : Down ν i := by
  have := μ.rowLen_anti i (i+1) (by omega)
  rw [Down, h.row, h.row, ite_eq_right (by omega), ite_eq_left rfl]
  omega

theorem Adds.grow (h : Adds μ ν (i,j)) : h.up.grow = ν := by
  apply YoungDiagram.ext
  rw [h.up.adds.2,h.2,h.column]

theorem Adds.shrink (h : Adds μ ν (i,j)) : h.down.shrink = μ := by
  apply YoungDiagram.ext
  have he : ν.rowLen i - 1 = j := by rw [h.row,ite_eq_left rfl,h.column]; omega
  change ν.cells.erase (i,ν.rowLen i - 1) = μ.cells
  rw [he, h.2, erase_insert h.1]

theorem exists_down (h : 0 < μ.card) : ∃ i, Down μ i := by
  obtain ⟨⟨i,j⟩,hi⟩ := Finset.card_pos.mp h
  have ht : i < μ.colLen 0 :=
    row_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (mem_iff_lt_rowLen.mp hi))
  let k := μ.colLen 0 - 1
  have hp : 0 < μ.rowLen k := row_pos.mpr (by unfold k; omega)
  exact ⟨k, show μ.rowLen (k+1) < μ.rowLen k by rw [row_zero (by unfold k; omega)]; exact hp⟩

end QuantumSwitch.Young
