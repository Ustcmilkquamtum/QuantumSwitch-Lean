import Accuracy.TwoSidedCorrection.PortStatistics

/-!
# Exact missing mass by row

We transport the retained weights along the edges of Young's lattice.
Each shorter diagram contributes to one choice of row at a time. This
preserves the factor 1/d in the estimate of the missing amplitude.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Young Finset
open scoped Classical

noncomputable section

variable {d n i : ℕ} {μ ν : YoungDiagram} {a : YoungDiagram → ℝ}

theorem Full.up (h : Full d μ) (hi : i ∈ range d) : Up μ i := by
  cases i with
  | zero => trivial
  | succ i => exact h.removable i (mem_range.mpr (by have := mem_range.mp hi; omega))

theorem Full.shrink_grow (h : Full d μ) (hi : i ∈ range d) :
    shrink (grow μ i) i = μ := by
  have he := add_grow (h.up hi)
  rw [shrink_eq he.down, he.shrink]

theorem Full.grow_shrink (h : Full d ν) (hi : i ∈ range d) :
    grow (shrink ν i) i = ν := by
  have he := add_shrink (h.removable i hi)
  rw [grow_eq he.up, he.grow]

theorem Full.grow_ratio (h : Full d μ) (hi : i ∈ range d) :
    ratioAt d (grow μ i) i = residue (node μ) 1 (range d) i := by
  have he := add_grow (h.up hi)
  rw [ratioAt, h.shrink_grow hi, weyl_cast, weyl_cast, he.weylR_up h.height,
    upward, ite_eq_left (mem_range.mp hi), mul_comm, mul_div_cancel_right₀ _ (weylR_pos h.height).ne']

def addition (d : ℕ) (a : YoungDiagram → ℝ) (μ : YoungDiagram) (i : ℕ) :=
  a μ ^ 2 * ratioAt d (grow μ i) i / d

def escaping (d : ℕ) (a : YoungDiagram → ℝ) (μ : YoungDiagram) (i : ℕ) :=
  if a (grow μ i) = 0 then addition d a μ i else 0

def leak (d : ℕ) (a : YoungDiagram → ℝ) (μ : YoungDiagram) :=
  ∑ i ∈ range d, escaping d a μ i

def variation (d : ℕ) (a : YoungDiagram → ℝ) (ν : YoungDiagram) :=
  ∑ i ∈ range d, probability d a (ν,i) * (singular d a a (ν,i) - 1) ^ 6

theorem leak_nonneg : 0 ≤ leak d a μ := by
  unfold leak
  exact sum_nonneg fun i _ => by unfold escaping addition ratioAt; split <;> positivity

theorem variation_nonneg : 0 ≤ variation d a ν :=
  sum_nonneg fun i _ => mul_nonneg probability_nonneg (by positivity)

theorem Full.addition_total (h : Full d μ) (hd : 0 < d) :
    ∑ i ∈ range d, addition d a μ i = a μ ^ 2 := by
  have he (i : ℕ) (hi : i ∈ range d) :
      addition d a μ i = a μ ^ 2 * residue (node μ) 1 (range d) i / d := by
    rw [addition, h.grow_ratio hi]
  rw [sum_congr rfl he, ← Finset.sum_div, ← Finset.mul_sum,
    (moments 1 (node_injective μ) (range d)).1, card_range, mul_div_cancel_right₀ _ (by positivity)]

theorem image_transport (hm : Family d n a) (hn : Family d (n+1) a) (hi : i ∈ range d) :
    ∑ ν ∈ occupied (n+1) a, probability d a (ν,i) * singular d a a (ν,i) ^ 2 =
      ∑ μ ∈ (occupied n a).filter (fun μ => a (grow μ i) ≠ 0), addition d a μ i := by
  let S := (occupied (n+1) a).filter (fun ν => a (shrink ν i) ≠ 0)
  have hs : ∑ ν ∈ S, probability d a (ν,i) * singular d a a (ν,i) ^ 2 =
      ∑ ν ∈ occupied (n+1) a, probability d a (ν,i) * singular d a a (ν,i) ^ 2 := by
    apply sum_subset (filter_subset _ _)
    intro ν hv he
    have hz : a (shrink ν i) = 0 :=
      Classical.byContradiction (fun hp => he (mem_filter.mpr ⟨hv,hp⟩))
    simp [singular, hz]
  rw [← hs]
  refine sum_bij' (fun ν _ => shrink ν i) (fun μ _ => grow μ i) ?_ ?_ ?_ ?_ ?_
  · intro ν hv
    obtain ⟨hn',hz⟩ := mem_filter.mp hv
    obtain ⟨hc,ha⟩ := mem_occupied.mp hn'
    have hf := hn ν hn'
    exact mem_filter.mpr ⟨mem_occupied.mpr ⟨hf.shrink_size hc hi,hz⟩,
      by rw [hf.grow_shrink hi]; exact ha⟩
  · intro μ hv
    obtain ⟨hm',hz⟩ := mem_filter.mp hv
    obtain ⟨hc,ha⟩ := mem_occupied.mp hm'
    have hf := hm μ hm'
    have ht := (add_grow (hf.up hi)).size.trans (congrArg Nat.succ hc)
    exact mem_filter.mpr ⟨mem_occupied.mpr ⟨ht,hz⟩, by rw [hf.shrink_grow hi]; exact ha⟩
  · exact fun ν hv => (hn ν (mem_filter.mp hv).1).grow_shrink hi
  · exact fun μ hv => (hm μ (mem_filter.mp hv).1).shrink_grow hi
  intro ν hv
  have ht := (mem_filter.mp hv).1
  rw [weight_times_sq (mem_occupied.mp ht).2 (hn ν ht) hi, addition, (hn ν ht).grow_shrink hi]

theorem loss_sum (hd : 0 < d) (hm : Family d n a) (hn : Family d (n+1) a) :
    loss d n a a = ∑ μ ∈ occupied n a, leak d a μ := by
  rw [loss, law, edges, grid, sum_product, sum_comm]
  rw [sum_congr rfl (fun i hi => image_transport hm hn hi)]
  simp only [sum_filter]
  rw [sum_comm, mass, ← sum_sub_distrib]
  refine sum_congr rfl fun μ hv => ?_
  rw [← (hm μ hv).addition_total (a := a) hd, ← sum_sub_distrib, leak]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : a (grow μ i) = 0 <;> simp [escaping,he]

theorem variation_sum :
    law d n a (fun p => (singular d a a p - 1) ^ 6) =
      ∑ ν ∈ occupied (n+1) a, variation d a ν := by
  rw [law, edges, grid, sum_product]
  rfl

end

end QuantumSwitch.Accuracy.TwoSided.Ports
