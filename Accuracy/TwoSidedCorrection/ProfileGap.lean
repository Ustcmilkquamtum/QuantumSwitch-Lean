import Accuracy.TwoSidedCorrection.ProfileBox
import Accuracy.TwoSidedCorrection.PortCoefficients
import Accuracy.TwoSidedCorrection.WeylRatio

/-!
# Signed gaps for every occupied row and its successor

The two parts of the residue product are indexed in opposite directions.
The signed harmonic cancellation therefore applies to both the occupied
shapes and the missing part of the receiver support.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Profile

open Young Finset Ports WeylRatio

noncomputable section

variable {d L i j : ℕ} {ν : YoungDiagram}

def Near (d L : ℕ) (ν : YoungDiagram) : Prop :=
  ∀ i ∈ range d, offset d L i < ν.rowLen i ∧ ν.rowLen i ≤ offset d L i + L + 1

theorem InBox.near (h : InBox d L ν) : Near d L ν :=
  fun i hi => ⟨(h.bound i hi).1, (h.bound i hi).2.trans (Nat.le_succ _)⟩

theorem InBox.grow_near (h : InBox d L ν) (hL : 0 < L) (hi : i ∈ range d) :
    Near d L (grow ν i) := by
  intro k hk
  have ht := h.bound k hk
  rw [(add_grow (h.up hL hi)).row]
  split <;> omega

theorem offset_real (hi : i < d) :
    (offset d L i : ℝ) = 4 * ((d : ℝ) - 1 - i) * L := by
  rw [offset, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : i ≤ d-1),
    Nat.cast_sub (by omega : 1 ≤ d)]
  push_cast
  rfl

theorem Near.center (h : Near d L ν) (hi : i < d) :
    1 ≤ node ν i - (4 * ((d : ℝ) - 1) * L - (4 * (L : ℝ) + 1) * i) ∧
    node ν i - (4 * ((d : ℝ) - 1) * L - (4 * (L : ℝ) + 1) * i) ≤ L + 1 := by
  obtain ⟨hl,hu⟩ := h i (mem_range.mpr hi)
  have ha : (offset d L i : ℝ) + 1 ≤ ν.rowLen i := by exact_mod_cast hl
  have hb : (ν.rowLen i : ℝ) ≤ (offset d L i : ℝ) + L + 1 := by exact_mod_cast hu
  rw [offset_real hi] at ha hb
  unfold node
  constructor <;> linarith

theorem Near.gap (h : Near d L ν) (hi : i < d) (hj : j < d) :
    |(node ν i - node ν j) - (4 * (L : ℝ) + 1) * ((j : ℝ) - i)| ≤ L := by
  rw [abs_le]
  obtain ⟨hl,hu⟩ := h.center hi
  obtain ⟨ha,hb⟩ := h.center hj
  constructor <;> linarith

theorem Near.left_bound (h : Near d L ν) (hi : i < d) :
    GapBound L (-1) (fun j => node ν i - node ν (i - 1 - j)) i := by
  intro j hj
  have hg := h.gap hi (by omega : i - 1 - j < d)
  rw [Nat.cast_sub (by omega : j ≤ i-1), Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one] at hg
  convert hg using 2
  ring

theorem Near.right_bound (h : Near d L ν) (hi : i < d) :
    GapBound L 1 (fun j => node ν i - node ν (i+1+j)) (d-1-i) := by
  intro j hj
  have hg := h.gap hi (by omega : i + 1 + j < d)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hg
  convert hg using 2
  ring

theorem ratio_split (h : Full d ν) (hi : i ∈ range d) :
    ratioAt d ν i = sideRatio (fun j => node ν i - node ν (i-1-j)) i *
      sideRatio (fun j => node ν i - node ν (i+1+j)) (d-1-i) := by
  have hh := add_shrink (h.removable i hi)
  have hr : ratioAt d ν i = (residue (node ν) (-1) (range d) i)⁻¹ := by
    rw [ratioAt, weyl_cast, weyl_cast, hh.weylR_down h.height, div_eq_mul_inv, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (weylR_pos h.height).ne', one_mul]
  let f (j : ℕ) := (1 - (node ν i - node ν j)⁻¹)⁻¹
  have hs : (residue (node ν) (-1) (range d) i)⁻¹ =
      ∏ j ∈ (range d).erase i, f j := by
    simp only [residue, ← prod_inv_distrib, f, neg_div, one_div, sub_eq_add_neg]
  have he : (∏ j ∈ (range d).erase i, f j) = ∏ j ∈ range d, f j := by
    rw [← mul_prod_erase (range d) f hi]
    simp [f]
  have hn : i+1+(d-1-i) = d := by have := mem_range.mp hi; omega
  have hp := prod_range_add f (i+1) (d-1-i)
  rw [hn, prod_range_succ, show f i = 1 by simp [f], mul_one, ← prod_range_reflect f i] at hp
  rw [hr, hs, he]
  exact hp

theorem log_ratio (h : Full d ν) (hn : Near d L ν) (hL : 0 < L) (hi : i ∈ range d) :
    |Real.log (ratioAt d ν i)| ≤ 3 * rowWeight i (d-1-i) / L := by
  rw [ratio_split h hi]
  exact (ratio_bound (by exact_mod_cast hL) _ _ _ _ (hn.left_bound (mem_range.mp hi))
    (hn.right_bound (mem_range.mp hi))).2

end

end QuantumSwitch.Accuracy.TwoSided.Profile
