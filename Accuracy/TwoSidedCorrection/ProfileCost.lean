import Accuracy.TwoSidedCorrection.ProfileProduct
import Accuracy.TwoSidedCorrection.ProfileLoss
import Accuracy.TwoSidedCorrection.ProfileScalar

/-!
# Unconditioned sixth moment and missing component

The shorter diagram law is summed in the direction of adding a box.
This produces one endpoint mass per row, with the factor 1/d.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Profile

open Young Finset Ports SineProfile Real WeylRatio

noncomputable section

variable {d L : ℕ} {c : ℝ}

def offsetCost :=
  3 ^ 6 * averageConstant 6 + 8192 * (364 * π) ^ 6 * averageConstant 0

def endCost := 8192 * π ^ 12 * averageConstant 0

theorem diagram_singular (h : Normal L c) (hL : 0 < L) (j : Box d L) (i : Fin d) :
    singular d (amplitude d L c) (amplitude d L c) (diagram j,i) =
      ratioAt d (diagram j) i * step L c (j i).val := by
  have hp := (amplitude_ne h).mpr (in_box j)
  simp only [singular, amplitude_removed h hL j i]
  field_simp

theorem diagram_variation (h : Normal L c) (hL : 0 < L) (j : Box d L) (i : Fin d) :
    let a := amplitude d L c
    probability d a (diagram j,i) * (singular d a a (diagram j,i) - 1) ^ 6 ≤
      64 / d * exp (7 * rowB d L i) *
        (pointMass d L c j * rowB d L i ^ 6 +
         pointMass d L c j * |step L c (j i).val - 1| ^ 6) := by
  intro a
  have hf := (in_box j).full hL
  have hi := mem_range.mpr i.isLt
  have hh := log_ratio hf (in_box j).near hL hi
  have he := exp_sixth (hf.ratio_pos hi) hh (step L c (j i).val)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left he
    (show 0 ≤ pointMass d L c j / d by unfold pointMass; positivity)).trans (le_of_eq ?_))
  · unfold a
    rw [diagram_singular h hL j i, probability, pointMass]
    dsimp only
    ring
  unfold rowB
  ring

theorem row_variation (h : Normal L c) (hL : 0 < L) (i : Fin d) :
    let a := amplitude d L c
    ∑ j : Box d L, probability d a (diagram j,i) * (singular d a a (diagram j,i) - 1) ^ 6 ≤
      64 / d * (exp (7 * rowB d L i) *
        (rowB d L i ^ 6 + 8192 * (364 * π) ^ 6 * (L : ℝ)⁻¹ ^ 6)) := by
  intro a
  refine (sum_le_sum (s := univ) (fun j _ => diagram_variation h hL j i)).trans ?_
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.sum_mul, h.total, one_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h.variation hL i)) (exp_pos _).le)
    (by positivity)

theorem variation_bound (h : Normal L c) (hL : 84 ≤ L) (hd : 0 < d) :
    ∑ j : Box d L, Ports.variation d (amplitude d L c) (diagram j) ≤
      64 * offsetCost * (L : ℝ)⁻¹ ^ 6 := by
  unfold Ports.variation
  rw [sum_comm]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (row_sum_sixth hL d)
    (show 0 ≤ (64 : ℝ) / d by positivity)).trans (le_of_eq ?_))
  · rw [Finset.mul_sum]
    exact sum_le_sum fun i hi => row_variation h (by omega) ⟨i,mem_range.mp hi⟩
  unfold offsetCost
  field_simp

theorem diagram_leak (h : Normal L c) (hL : 0 < L) (j : Box d L) (i : Fin d) :
    escaping d (amplitude d L c) (diagram j) i ≤
      exp (rowB d L i) / d * (if (j i).val = L then pointMass d L c j else 0) := by
  have hi := mem_range.mpr i.isLt
  have hf := (in_box j).grown hL hi
  have hh := log_ratio hf ((in_box j).grow_near hL hi) hL hi
  have he := (exp_bounds (hf.ratio_pos hi) hh).1
  simp only [escaping, missing_iff h hL j i]
  split
  · rw [addition, pointMass, div_mul_eq_mul_div, mul_comm (exp _)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (by positivity)
  simp

theorem row_leak (h : Normal L c) (hL : 0 < L) (i : Fin d) :
    ∑ j : Box d L, escaping d (amplitude d L c) (diagram j) i ≤
      8192 * π ^ 12 * (L : ℝ)⁻¹ ^ 13 / d * exp (rowB d L i) := by
  refine (sum_le_sum (s := univ) (fun j _ => diagram_leak h hL j i)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (h.end_mass hL i) (by positivity)).trans
    (le_of_eq (by ring))

theorem leak_bound (h : Normal L c) (hL : 84 ≤ L) (hd : 0 < d) :
    ∑ j : Box d L, leak d (amplitude d L c) (diagram j) ≤
      endCost * (L : ℝ)⁻¹ ^ 13 := by
  unfold leak
  rw [sum_comm]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (row_sum_end hL d)
    (show 0 ≤ 8192 * π ^ 12 * (L : ℝ)⁻¹ ^ 13 / d by positivity)).trans (le_of_eq ?_))
  · rw [Finset.mul_sum]
    exact sum_le_sum fun i hi => row_leak h (by omega) ⟨i,mem_range.mp hi⟩
  unfold endCost
  field_simp

end

end QuantumSwitch.Accuracy.TwoSided.Profile
