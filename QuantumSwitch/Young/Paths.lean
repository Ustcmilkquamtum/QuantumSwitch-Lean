import QuantumSwitch.Young.WeylProduct

/-! # Counting saturated paths in Young's lattice -/

open Finset
noncomputable section
namespace QuantumSwitch.Young

variable {μ ν : YoungDiagram} {d n : ℕ}

def paths : ℕ → YoungDiagram → ℕ
  | 0, _ => 1
  | m+1, ν => ∑ i ∈ lower ν (m+1), paths m (shrink ν i)

/-- Number of standard tableaux, obtained by removing their last entry. -/
def specht (μ : YoungDiagram) := paths μ.card μ

theorem specht_zero (hn : μ.card = 0) : specht μ = 1 := by rw [specht,hn,paths]

theorem lower_eq (hd : μ.colLen 0 ≤ d) (hn : μ.colLen 0 ≤ n) :
    lower μ d = lower μ n := by
  ext
  rw [mem_lower hd, mem_lower hn]

theorem specht_sum (hn : ν.card = n+1) (hd : ν.colLen 0 ≤ d) :
    specht ν = ∑ i ∈ lower ν d, specht (shrink ν i) := by
  rw [specht,hn,paths, lower_eq ((colLen_le ν 0).trans hn.le) hd]
  refine sum_congr rfl (fun i hi => ?_)
  have hh := (add_shrink ((mem_lower hd).mp hi)).size
  rw [specht, Nat.succ.inj (hh.symm.trans hn)]

theorem specht_pos (μ : YoungDiagram) : 0 < specht μ := by
  induction μ using WellFounded.induction
    (measure (fun μ : YoungDiagram => μ.card)).wf with
  | h μ ih =>
    cases hn : μ.card with
    | zero => rw [specht_zero hn]; exact one_pos
    | succ n =>
      obtain ⟨i,hi⟩ := exists_down (by omega : 0 < μ.card)
      rw [specht_sum hn (le_refl _)]
      apply Finset.sum_pos'
      · exact fun _ _ => Nat.zero_le _
      refine ⟨i,(mem_lower le_rfl).mpr hi,ih _ ?_⟩
      change (shrink μ i).card < μ.card
      have := (add_shrink hi).size
      omega

theorem sum_rows (hd : μ.colLen 0 ≤ d) : ∑ i ∈ range d, μ.rowLen i = μ.card := by
  have he (i : ℕ) : μ.rowLen i = ∑ p ∈ μ.cells, if p.1 = i then 1 else 0 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row]
    simp
  simp_rw [he]
  rw [sum_comm]
  have hh (p : ℕ × ℕ) (hp : p ∈ μ.cells) : p.1 ∈ range d := by
    apply mem_range.mpr
    exact (YoungDiagram.mem_iff_lt_colLen.mp hp).trans_le
      ((μ.colLen_anti 0 p.2 (Nat.zero_le _)).trans hd)
  calc
    _ = ∑ _p ∈ μ.cells, (1 : ℕ) := sum_congr rfl (fun p hp => by simp [hh p hp])
    _ = _ := by simp [YoungDiagram.card]

theorem sum_nodes (hd : μ.colLen 0 ≤ d) :
    ∑ i ∈ range d, node μ i = μ.card - (d : ℝ) * (d-1 : ℝ) / 2 := by
  have he (r : ℕ) : ∑ i ∈ range r, (i : ℝ) = (r : ℝ) * (r - 1 : ℝ) / 2 := by
    induction r with
    | zero => simp
    | succ r ih => rw [sum_range_succ,ih]; push_cast; ring
  simp only [node,sum_sub_distrib,he,← Nat.cast_sum,sum_rows hd]

theorem removal_sum (hd : μ.colLen 0 ≤ d) :
    ∑ i ∈ lower μ d, (d + exitNode μ i) * residue (node μ) (-1) (range d) i =
      (μ.card : ℝ) := by
  classical
  have hz (i : ℕ) (hi : i < d) (hn : ¬Down μ i) :
      (d + exitNode μ i) * residue (node μ) (-1) (range d) i = 0 := by
    have he : μ.rowLen (i+1) = μ.rowLen i :=
      le_antisymm (μ.rowLen_anti _ _ (by omega)) (le_of_not_gt hn)
    by_cases hl : i+1 < d
    · apply mul_eq_zero_of_right
      unfold residue
      apply prod_eq_zero (i := i+1) (by simp [hl])
      rw [show node μ i - node μ (i+1) = 1 by rw [node,node,he];push_cast;ring]
      norm_num
    have ht : i+1 = d := by omega
    have hr := row_zero (hd.trans ht.symm.le)
    rw [exitNode,node,← he, hr,← ht]
    push_cast
    ring
  rw [lower, sum_filter]
  have hf (i : ℕ) (hi : i ∈ range d) :
      (if Down μ i then (d + exitNode μ i) * residue (node μ) (-1) (range d) i else 0) =
        (d-1 : ℝ) * residue (node μ) (-1) (range d) i +
          residue (node μ) (-1) (range d) i * node μ i := by
    rw [show (d-1 : ℝ) * residue (node μ) (-1) (range d) i +
          residue (node μ) (-1) (range d) i * node μ i =
        (d + exitNode μ i) * residue (node μ) (-1) (range d) i by unfold exitNode;ring]
    split
    · rfl
    exact (hz i (mem_range.mp hi) (by assumption)).symm
  obtain ⟨ha,hb⟩ := moments (-1) (node_injective μ) (range d)
  rw [sum_congr rfl hf,sum_add_distrib,← mul_sum,ha,hb,card_range,sum_nodes hd]
  ring

end QuantumSwitch.Young
