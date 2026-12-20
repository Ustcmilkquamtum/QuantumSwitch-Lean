import QuantumSwitch.Young.Contents
import Mathlib.Combinatorics.Young.YoungDiagram

/-! # Integral weights and ranks on a diagonal -/

open Equiv
noncomputable section
namespace QuantumSwitch.Young

variable {n : ℕ}

/-- A word of contents, written in the order in which the boxes are added. -/
structure Admissible (z : Fin n → ℤ) : Prop where
  first : ∀ i, i.val = 0 → z i = 0
  earlier : ∀ j, 0 < j.val → ∃ i < j, z j - z i = 1 ∨ z j - z i = -1
  between : ∀ i j, i < j → z i = z j → ∀ a, (a - z i = 1 ∨ a - z i = -1) →
    ∃ k, i < k ∧ k < j ∧ z k = a

def word (x : Fin n → ℝ) (i : Fin n) : ℤ := ⌊x i⌋

section Spectral

variable {E : Type} [Fintype E] [DecidableEq E]
  {ρ : Perm (Fin n) →* Matrix E E ℂ} {x : Fin n → ℝ}

theorem Weight.cast_word (hx : Weight ρ x) (h : UnitaryRep ρ) (i : Fin n) :
    (word x i : ℝ) = x i := by
  obtain ⟨m,hm,_⟩ := hx.integral h i
  rw [word, ← hm, Int.floor_intCast]

theorem Weight.admissible (hx : Weight ρ x) (h : UnitaryRep ρ) :
    Admissible (word x) where
  first i hi := by simp [word, hx.first hi]
  earlier j hj := by
    obtain ⟨i,hi,he⟩ := hx.predecessor h hj
    refine ⟨i,hi,?_⟩
    rw [← hx.cast_word h j, ← hx.cast_word h i] at he
    have hg : (word x j - word x i)^2 = 1 := by exact_mod_cast he
    have := sq_eq_one_iff.mp hg
    omega
  between i j hij he a ha := by
    have hx' : x i = x j := by rw [← hx.cast_word h i, ← hx.cast_word h j, he]
    have ht : (a - word x i)^2 = 1 := sq_eq_one_iff.mpr (by omega)
    obtain ⟨k,hk,hk',he'⟩ := hx.between h hij hx' ((a - word x i : ℤ) : ℝ)
      (by exact_mod_cast ht)
    refine ⟨k,hk,hk',?_⟩
    rw [← hx.cast_word h k, ← hx.cast_word h i, Int.cast_sub] at he'
    exact_mod_cast (show (word x k : ℝ) = a by linarith)

end Spectral

variable {z : Fin n → ℤ} {a : ℤ} {i j : Fin n} {k t : ℕ}

theorem Admissible.pos (h : Admissible z) (haj : a ≤ z j) (ha : 0 < a) :
    ∃ i < j, z i = a - 1 := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hj : 0 < j.val := by
      by_contra! he
      have := h.first j (by omega)
      omega
    obtain ⟨l,hl,he⟩ := h.earlier j hj
    by_cases hh : a ≤ z l
    · obtain ⟨i,hi,hz⟩ := ih l hl hh
      exact ⟨i,hi.trans hl,hz⟩
    exact ⟨l,hl,by omega⟩

theorem Admissible.neg (h : Admissible z) (haj : z j ≤ a) (ha : a < 0) :
    ∃ i < j, z i = a + 1 := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hj : 0 < j.val := by
      by_contra! he
      have := h.first j (by omega)
      omega
    obtain ⟨l,hl,he⟩ := h.earlier j hj
    by_cases hh : z l ≤ a
    · obtain ⟨i,hi,hz⟩ := ih l hl hh
      exact ⟨i,hi.trans hl,hz⟩
    exact ⟨l,hl,by omega⟩

def occurrences (z : Fin n → ℤ) (k : ℕ) (a : ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < k ∧ z i = a

def count (z : Fin n → ℤ) (k : ℕ) (a : ℤ) := (occurrences z k a).card

def index (z : Fin n → ℤ) (i : Fin n) := count z i.val (z i)

@[simp] theorem mem_occurrences :
    i ∈ occurrences z k a ↔ i.val < k ∧ z i = a := by simp [occurrences]

theorem count_mono (z : Fin n → ℤ) (a : ℤ) (h : k ≤ t) : count z k a ≤ count z t a :=
  Finset.card_le_card (by
    intro i hi
    rw [mem_occurrences] at *
    exact ⟨hi.1.trans_le h,hi.2⟩)

theorem count_lt (hk : i.val < k) (hz : z i = a) : count z i.val a < count z k a := by
  apply Finset.card_lt_card
  refine ⟨?_, fun h => ?_⟩
  · intro j hj
    rw [mem_occurrences] at *
    exact ⟨hj.1.trans hk,hj.2⟩
  · exact lt_irrefl i.val (mem_occurrences.mp (h (mem_occurrences.mpr ⟨hk,hz⟩))).1

theorem index_lt (h : i < j) (hz : z i = z j) : index z i < index z j := by
  rw [index, index, hz]
  exact count_lt h hz

theorem index_inj (he : z i = z j) (h : index z i = index z j) : i = j := by
  rcases lt_trichotomy i j with hl|hl|hl
  · exact ((index_lt hl he).ne h).elim
  · exact hl
  · exact ((index_lt hl he.symm).ne h.symm).elim

theorem indices (z : Fin n → ℤ) (k : ℕ) (a : ℤ) :
    (occurrences z k a).image (index z) = Finset.range (count z k a) := by
  have hinj : Set.InjOn (index z) (occurrences z k a) := by
    intro i hi j hj he
    exact index_inj ((mem_occurrences.mp hi).2.trans (mem_occurrences.mp hj).2.symm) he
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hk,hz⟩ := mem_occurrences.mp hi
    rw [Finset.mem_range, index, hz]
    exact count_lt hk hz
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  exact le_rfl

theorem locate (h : t < count z k a) : ∃ i : Fin n, i.val < k ∧ z i = a ∧ index z i = t := by
  rw [← Finset.mem_range, ← indices] at h
  obtain ⟨i,hi,ht⟩ := Finset.mem_image.mp h
  exact ⟨i,(mem_occurrences.mp hi).1,(mem_occurrences.mp hi).2,ht⟩

end QuantumSwitch.Young
