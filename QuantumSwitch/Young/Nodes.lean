import QuantumSwitch.Young.Corners
import QuantumSwitch.Young.Residues
import QuantumSwitch.Young.Interpolation

/-! # Coordinates of the addable and removable boxes -/

open Finset
noncomputable section
namespace QuantumSwitch.Young

def node (μ : YoungDiagram) (i : ℕ) : ℝ := (μ.rowLen i : ℝ) - i
def exitNode (μ : YoungDiagram) (i : ℕ) : ℝ := node μ i - 1

variable {μ ν : YoungDiagram} {i j d : ℕ}

theorem node_gap (μ : YoungDiagram) (hi : i < j) : node μ j < node μ i := by
  unfold node
  have he : (μ.rowLen j : ℝ) ≤ μ.rowLen i := Nat.cast_le.mpr (μ.rowLen_anti _ _ hi.le)
  have hl : (i : ℝ) < j := Nat.cast_lt.mpr hi
  linarith

theorem node_injective (μ : YoungDiagram) : Function.Injective (node μ) :=
  StrictAnti.injective (fun _ _ => node_gap μ)

theorem exitNode_injective (μ : YoungDiagram) : Function.Injective (exitNode μ) :=
  fun _ _ he => node_injective μ (sub_left_injective he)

theorem Down.disjoint (h : Down μ j) (i : ℕ) : node μ i ≠ exitNode μ j := by
  by_cases hi : i ≤ j
  · have : node μ j ≤ node μ i := by
      rcases hi.eq_or_lt with rfl|hlt
      · rfl
      exact (node_gap μ hlt).le
    unfold exitNode
    linarith
  have ht : j + 1 ≤ i := by omega
  have hm := lt_of_le_of_lt (μ.rowLen_anti _ _ ht) h
  have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast ht
  have hm' : (μ.rowLen i : ℝ) < μ.rowLen j := Nat.cast_lt.mpr hm
  unfold exitNode node
  linarith

theorem Adds.node (h : Adds μ ν (i,j)) :
    ((Young.total ν - Young.total μ : ℤ) : ℝ) = Young.node μ i := by
  rw [h.total, add_sub_cancel_left, h.column, content, Young.node]
  simp

theorem Adds.exitNode (h : Adds μ ν (i,j)) :
    ((Young.total ν - Young.total μ : ℤ) : ℝ) = Young.exitNode ν i := by
  rw [h.node,Young.exitNode,Young.node,Young.node,h.row,ite_eq_left rfl]
  push_cast
  ring

theorem Adds.shift (h : Adds μ ν (i,j)) (k : ℕ) :
    Young.node ν k = Young.node μ k + if k = i then 1 else 0 := by
  rw [Young.node,Young.node,h.row]
  split <;> push_cast <;> ring

/-- Padding by an empty row allows a transition of weight zero at i=d. -/
def upward (d : ℕ) (μ : YoungDiagram) (i : ℕ) : ℝ :=
  if i < d then residue (node μ) 1 (range d) i else 0

theorem upward_zero {i : ℕ} (h : ¬Up μ i) : upward d μ i = 0 := by
  unfold upward
  split
  · rename_i hi
    cases i with
    | zero => exact (h trivial).elim
    | succ i =>
      have hr : μ.rowLen (i+1) = μ.rowLen i := le_antisymm
        (μ.rowLen_anti _ _ (by omega)) (le_of_not_gt (show ¬Down μ i from h))
      unfold residue
      apply Finset.prod_eq_zero (i := i) (by simp; omega)
      rw [show node μ (i+1) - node μ i = -1 by rw [node,node,hr]; push_cast; ring]
      norm_num
  rfl

theorem sum_upward (μ : YoungDiagram) (d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ higher μ d, f i * upward d μ i =
      ∑ i ∈ range d, f i * residue (node μ) 1 (range d) i := by
  classical
  rw [higher, Finset.sum_filter]
  have he (i : ℕ) (_hi : i ∈ range (d+1)) :
      (if Up μ i then f i * upward d μ i else 0) = f i * upward d μ i := by
    split
    · rfl
    rename_i hn
    rw [upward_zero hn, mul_zero]
  rw [sum_congr rfl he, sum_range_succ, upward, ite_eq_right (lt_irrefl d), mul_zero, add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [upward, ite_eq_left (mem_range.mp hi)]

theorem upward_sum (μ : YoungDiagram) (d : ℕ) :
    ∑ i ∈ higher μ d, upward d μ i = d := by
  have he := sum_upward μ d (fun _ => 1)
  simp only [one_mul] at he
  rw [he, (moments 1 (node_injective μ) (range d)).1,card_range]

theorem upward_resolvent (hd : μ.colLen 0 ≤ d) (hj : Down μ j) :
    ∑ i ∈ higher μ d, (node μ i - exitNode μ j)⁻¹ * upward d μ i = 1 := by
  rw [sum_upward]
  have he := partial_fractions 1 (node_injective μ) (s := range d) (exitNode μ j)
    (fun i _ => (hj.disjoint i).symm)
  have hz : ratio (node μ) 1 (range d) (exitNode μ j) = 0 := by
    unfold ratio
    apply prod_eq_zero (mem_range.mpr (hj.lt.trans_le hd))
    rw [exitNode, sub_right_comm, sub_self]
    norm_num
  have hf (i : ℕ) (_hi : i ∈ range d) :
      1 * residue (node μ) 1 (range d) i / (exitNode μ j - node μ i) =
        -((node μ i - exitNode μ j)⁻¹ * residue (node μ) 1 (range d) i) := by
    rw [← neg_sub,div_neg,one_mul,div_eq_mul_inv,mul_comm]
  rw [hz, sum_congr rfl hf, sum_neg_distrib] at he
  exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact he.symm)).symm

end QuantumSwitch.Young
