import QuantumSwitch.Young.Nodes

/-! # Reindexing sums over consecutive levels of Young's lattice -/

open Finset
open scoped Classical
noncomputable section
namespace QuantumSwitch.Young

def grow (μ : YoungDiagram) (i : ℕ) : YoungDiagram := if h : Up μ i then h.grow else μ
def shrink (μ : YoungDiagram) (i : ℕ) : YoungDiagram := if h : Down μ i then h.shrink else μ

variable {μ ν : YoungDiagram} {i j d n : ℕ}

theorem grow_eq (h : Up μ i) : grow μ i = h.grow := dite_eq_left h
theorem shrink_eq (h : Down μ i) : shrink μ i = h.shrink := dite_eq_left h

theorem add_grow (h : Up μ i) : Adds μ (grow μ i) (i,μ.rowLen i) := by
  rw [grow_eq h]
  exact h.adds

theorem add_shrink (h : Down μ i) : Adds (shrink μ i) μ (i,μ.rowLen i - 1) := by
  rw [shrink_eq h]
  exact h.adds

theorem grow_injective (hi : Up μ i) (hj : Up μ j) (he : grow μ i = grow μ j) : i = j := by
  apply node_injective μ
  rw [← (add_grow hi).node,← (add_grow hj).node,he]

theorem shrink_injective (hi : Down μ i) (hj : Down μ j) (he : shrink μ i = shrink μ j) :
    i = j := by
  apply exitNode_injective μ
  rw [← (add_shrink hi).exitNode,← (add_shrink hj).exitNode,he]

theorem upper_level (h : μ.card = n) (hd : μ.colLen 0 ≤ d) :
    (shapes (n+1)).filter (Branch μ) = (higher μ d).image (grow μ) := by
  ext ν
  rw [mem_filter, mem_shapes, mem_image]
  constructor
  · rintro ⟨_,⟨⟨i,j⟩,ha⟩⟩
    exact ⟨i, (mem_higher hd).mpr ha.up, (grow_eq ha.up).trans ha.grow⟩
  rintro ⟨i,hi,rfl⟩
  have ha := add_grow ((mem_higher hd).mp hi)
  exact ⟨ha.size.trans (congrArg Nat.succ h),_,ha⟩

theorem lower_level (h : ν.card = n+1) (hd : ν.colLen 0 ≤ d) :
    (shapes n).filter (fun μ => Branch μ ν) = (lower ν d).image (shrink ν) := by
  ext μ
  rw [mem_filter, mem_shapes, mem_image]
  constructor
  · rintro ⟨_,⟨⟨i,j⟩,ha⟩⟩
    exact ⟨i, (mem_lower hd).mpr ha.down, (shrink_eq ha.down).trans ha.shrink⟩
  rintro ⟨i,hi,rfl⟩
  have ha := add_shrink ((mem_lower hd).mp hi)
  exact ⟨Nat.succ.inj (ha.size.symm.trans h),_,ha⟩

variable {E : Type*} [AddCommMonoid E]

theorem sum_higher (h : μ.card = n) (hd : μ.colLen 0 ≤ d) (f : YoungDiagram → E)
    (hf : ∀ ν, ¬Branch μ ν → f ν = 0) :
    ∑ i ∈ higher μ d, f (grow μ i) = ∑ ν ∈ shapes (n+1), f ν := by
  have hi : Set.InjOn (grow μ) (higher μ d) :=
    fun _ hx _ hy => grow_injective ((mem_higher hd).mp hx) ((mem_higher hd).mp hy)
  rw [← sum_image hi, ← upper_level h hd]
  exact sum_subset (filter_subset _ _) (fun ν hv hn =>
    hf ν fun he => hn (mem_filter.mpr ⟨hv,he⟩))

theorem sum_lower (h : ν.card = n+1) (hd : ν.colLen 0 ≤ d) (f : YoungDiagram → E)
    (hf : ∀ μ, ¬Branch μ ν → f μ = 0) :
    ∑ i ∈ lower ν d, f (shrink ν i) = ∑ μ ∈ shapes n, f μ := by
  have hi : Set.InjOn (shrink ν) (lower ν d) :=
    fun _ hx _ hy => shrink_injective ((mem_lower hd).mp hx) ((mem_lower hd).mp hy)
  rw [← sum_image hi, ← lower_level h hd]
  exact sum_subset (filter_subset _ _) (fun μ hv hn =>
    hf μ fun he => hn (mem_filter.mpr ⟨hv,he⟩))

theorem Adds.height (h : Adds μ ν (i,j)) :
    ν.colLen 0 = max (μ.colLen 0) (i+1) := by
  have he : ∀ k, k < ν.colLen 0 ↔ k < max (μ.colLen 0) (i+1) := by
    intro k
    rw [← row_pos,h.row,lt_max_iff,← row_pos]
    by_cases hk : k = i
    · subst k
      simp
    rw [ite_eq_right hk, add_zero]
    refine ⟨Or.inl, ?_⟩
    rintro (hp|hp)
    · exact hp
    have := h.up.le
    exact row_pos.mpr (by omega)
  exact le_antisymm (not_lt.mp (fun hi => lt_irrefl _ ((he _).mp hi)))
    (not_lt.mp (fun hi => lt_irrefl _ ((he _).mpr hi)))

end QuantumSwitch.Young
