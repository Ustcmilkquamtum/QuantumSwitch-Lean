import QuantumSwitch.Young.Diagram
import Mathlib.Data.Finset.Powerset

/-! # Finite diagrams and one-box extensions -/

noncomputable section
namespace QuantumSwitch.Young

variable {n : ℕ} {μ ν : YoungDiagram}

theorem rowLen_le (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ μ.card := by
  rw [YoungDiagram.rowLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem colLen_le (μ : YoungDiagram) (i : ℕ) : μ.colLen i ≤ μ.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem shapes_finite (n : ℕ) : Set.Finite {μ : YoungDiagram | μ.card = n} := by
  refine Set.Finite.of_injOn (f := YoungDiagram.cells)
    (t := (↑(Finset.range n ×ˢ Finset.range n).powerset : Set (Finset (ℕ × ℕ))))
    ?_ (fun _ _ _ _ he => YoungDiagram.ext he) (Finset.finite_toSet _)
  intro μ hμ
  change μ.card = n at hμ
  apply Finset.mem_powerset.mpr
  rintro ⟨i,j⟩ hp
  have h₁ := (YoungDiagram.mem_iff_lt_colLen.mp hp).trans_le (colLen_le μ _)
  have h₂ := (YoungDiagram.mem_iff_lt_rowLen.mp hp).trans_le (rowLen_le μ _)
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, ← hμ]
  exact ⟨h₁,h₂⟩

def shapes (n : ℕ) : Finset YoungDiagram := (shapes_finite n).toFinset

@[simp] theorem mem_shapes : μ ∈ shapes n ↔ μ.card = n := Set.Finite.mem_toFinset _

def total (μ : YoungDiagram) : ℤ := ∑ p ∈ μ.cells, content p

/-- One edge of Young's lattice. -/
def Adds (μ ν : YoungDiagram) (p : ℕ × ℕ) : Prop :=
  p ∉ μ ∧ ν.cells = insert p μ.cells

def Branch (μ ν : YoungDiagram) : Prop := ∃ p, Adds μ ν p

theorem Adds.size {p : ℕ × ℕ} (h : Adds μ ν p) : ν.card = μ.card + 1 := by
  rw [YoungDiagram.card, h.2, Finset.card_insert_of_notMem h.1]

theorem Adds.total {p : ℕ × ℕ} (h : Adds μ ν p) :
    Young.total ν = Young.total μ + content p := by
  rw [Young.total, Young.total, h.2, Finset.sum_insert h.1, add_comm]

theorem Adds.le {p : ℕ × ℕ} (h : Adds μ ν p) : μ ≤ ν := by
  rw [← YoungDiagram.cells_subset_iff, h.2]
  exact Finset.subset_insert _ _

theorem Adds.cell {p : ℕ × ℕ} (h : Adds μ ν p) : p ∈ ν := by
  rw [← YoungDiagram.mem_cells, h.2]
  exact Finset.mem_insert_self _ _

theorem Adds.bounds {p : ℕ × ℕ} (h : Adds μ ν p) :
    -(μ.colLen 0 : ℤ) ≤ content p ∧ content p ≤ (μ.rowLen 0 : ℤ) := by
  rcases p with ⟨a,b⟩
  have ha : a ≤ μ.colLen 0 := by
    by_contra! he
    have ht := h.cell
    have hh := ν.up_left_mem he.le (Nat.zero_le _) ht
    rw [← YoungDiagram.mem_cells, h.2, Finset.mem_insert, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_colLen] at hh
    simp [he.ne] at hh
  have hb : b ≤ μ.rowLen 0 := by
    by_contra! he
    have ht := h.cell
    have hh := ν.up_left_mem (Nat.zero_le _) he.le ht
    rw [← YoungDiagram.mem_cells, h.2, Finset.mem_insert, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen] at hh
    simp [he.ne] at hh
  simp only [content]
  omega

/- Total input to the functional calculus. The fallback is unreachable on the joint spectrum. -/
open Classical in
def shapeOf (z : Fin n → ℤ) : YoungDiagram := if h : Admissible z then h.shape else ⊥

theorem shapeOf_eq {z : Fin n → ℤ} (h : Admissible z) : shapeOf z = h.shape :=
  dite_eq_left h

theorem Admissible.sum {z : Fin n → ℤ} (h : Admissible z) :
    (∑ i, z i) = total h.shape := by
  rw [total, h.shape_cells, Finset.sum_image (cell_injective z).injOn]
  simp only [content_cell]

end QuantumSwitch.Young
