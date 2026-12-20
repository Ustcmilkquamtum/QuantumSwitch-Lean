import Accuracy.TwoSidedCorrection.ProfileProduct
import Accuracy.TwoSidedCorrection.ProfileLoss

/-!
# Disintegration by total number of boxes

The conditioning weight is the mass of the larger size. A missing
shorter size contributes zero and needs no special choice of a vector.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Profile

open Young Finset Ports
open scoped Classical

noncomputable section

variable {d L n : ℕ} {c : ℝ}

def sizes (d L : ℕ) : Finset ℕ :=
  univ.image (fun j : Box d L => (diagram j).card - 1)

theorem diagram_pos (hd : 0 < d) (hL : 0 < L) (j : Box d L) : 0 < (diagram j).card :=
  lt_of_lt_of_le (by positivity) ((in_box j).size hL).1

theorem occupied_image (h : Normal L c) :
    occupied n (amplitude d L c) =
      (univ.filter (fun j : Box d L => (diagram j).card = n)).image diagram := by
  ext ν
  rw [mem_occupied, amplitude_ne h, mem_image]
  constructor
  · rintro ⟨hn,hv⟩
    obtain ⟨j,rfl⟩ := hv.exists_diagram
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨(mem_filter.mp hj).2, in_box j⟩

theorem size_info (h : Normal L c) (hd : 0 < d) (hL : 0 < L) (hn : n ∈ sizes d L) :
    d ^ 2 ≤ n+1 ∧ n+1 ≤ (2*d^2 - d) * L ∧ 0 < mass (n+1) (amplitude d L c) := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hn
  rw [Nat.sub_add_cancel (diagram_pos hd hL j)]
  have hs := (in_box j).size hL
  refine ⟨hs.1,hs.2,?_⟩
  have hp := (amplitude_ne h).mpr (in_box j)
  exact sum_pos' (fun _ _ => sq_nonneg _)
    ⟨diagram j, mem_occupied.mpr ⟨rfl,hp⟩, sq_pos_of_ne_zero hp⟩

theorem sum_sizes (h : Normal L c) (hd : 0 < d) (hL : 0 < L) (f : YoungDiagram → ℝ) :
    ∑ n ∈ sizes d L, ∑ ν ∈ occupied (n+1) (amplitude d L c), f ν =
      ∑ j : Box d L, f (diagram j) := by
  simp only [occupied_image h, sum_image diagram_injective.injOn, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he (n : ℕ) : (diagram j).card = n+1 ↔ (diagram j).card - 1 = n := by
    have := diagram_pos hd hL j
    omega
  have hn : (diagram j).card - 1 ∈ sizes d L := mem_image_of_mem _ (mem_univ j)
  simp only [he, sum_ite_eq, hn, ite_true]

theorem sum_shorter (h : Normal L c) (f : YoungDiagram → ℝ) (hf : ∀ ν, 0 ≤ f ν) :
    ∑ n ∈ sizes d L, ∑ μ ∈ occupied n (amplitude d L c), f μ ≤
      ∑ j : Box d L, f (diagram j) := by
  simp only [occupied_image h, sum_image diagram_injective.injOn, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_ite_eq]
  split
  · exact le_rfl
  exact hf _

theorem mass_total (h : Normal L c) (hd : 0 < d) (hL : 0 < L) :
    ∑ n ∈ sizes d L, mass (n+1) (amplitude d L c) = 1 := by
  unfold mass
  rw [sum_sizes h hd hL]
  exact h.total d

def totalError (d n : ℕ) (a : YoungDiagram → ℝ) :=
  law d n a (fun p => (singular d a a p - 1) ^ 6) + loss d n a a

theorem total_bound (h : Normal L c) (hd : 0 < d) (hL : 0 < L) :
    ∑ n ∈ sizes d L, totalError d n (amplitude d L c) ≤
      (∑ j : Box d L, variation d (amplitude d L c) (diagram j)) +
      ∑ j : Box d L, leak d (amplitude d L c) (diagram j) := by
  simp only [totalError, variation_sum, loss_sum hd (family h hL) (family h hL),
    sum_add_distrib]
  exact add_le_add (sum_sizes h hd hL _).le (sum_shorter h _ (fun _ => leak_nonneg))

theorem choose_size (h : Normal L c) (hd : 0 < d) (hL : 0 < L) {B : ℝ}
    (hb : ∑ n ∈ sizes d L, totalError d n (amplitude d L c) ≤ B) :
    ∃ n ∈ sizes d L,
      totalError d n (amplitude d L c) ≤ mass (n+1) (amplitude d L c) * B := by
  have hs := mass_total h hd hL
  have hn : (sizes d L).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hs
    norm_num at hs
  by_contra! he
  have ht := sum_lt_sum_of_nonempty hn he
  rw [← Finset.sum_mul, hs, one_mul] at ht
  exact hb.not_gt ht

end

end QuantumSwitch.Accuracy.TwoSided.Profile
