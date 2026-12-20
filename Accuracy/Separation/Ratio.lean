import Accuracy.Separation.Bounds
import Mathlib.Analysis.Asymptotics.Defs

/-! # Draft 2, Corollary S6.1, including the actual supremum over dimensions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Separation

open TwoSided Filter Asymptotics
open scoped Topology

theorem sw_nonneg (d : Dimension) (ε : ℝ) : 0 ≤ sw d ε := Nat.cast_nonneg _
theorem dil_nonneg (d : Dimension) (ε : ℝ) : 0 ≤ dil d ε := Nat.cast_nonneg _

theorem fixed_dimension (d : Dimension) :
    sw d =Θ[𝓝[>] (0 : ℝ)] fun ε => ε ^ (-1/3 : ℝ) := by
  obtain ⟨c,hc,h⟩ := switch_bounds
  have hp := dim_pos d
  have hl : 0 < c * (d.val : ℝ)^(4/3 : ℝ) := by positivity
  constructor
  · apply IsBigO.of_bound (uniformConstant * (d.val : ℝ)^2)
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1/4 by norm_num)] with ε hε
    obtain ⟨h₀,h₁⟩ := hε
    rw [Real.norm_of_nonneg (sw_nonneg _ _),
      Real.norm_of_nonneg (Real.rpow_nonneg h₀.le _),
      show (-1/3 : ℝ) = -(1/3) by norm_num,Real.rpow_neg h₀.le,← div_eq_mul_inv]
    exact (h d ε h₀ h₁).2.2
  · apply IsBigO.of_bound (c * (d.val : ℝ)^(4/3 : ℝ))⁻¹
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1/4 by norm_num)] with ε hε
    obtain ⟨h₀,h₁⟩ := hε
    rw [Real.norm_of_nonneg (sw_nonneg _ _),
      Real.norm_of_nonneg (Real.rpow_nonneg h₀.le _),
      show (-1/3 : ℝ) = -(1/3) by norm_num,Real.rpow_neg h₀.le,
      le_inv_mul_iff₀ hl, mul_assoc, ← div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le).trans (h d ε h₀ h₁).2.1

def ratio (ε : ℝ) := ⨆ d : Dimension, sw d ε / dil d ε

theorem dimension_ratios :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      ∀ d : Dimension, 0 < dil d ε ∧ sw d ε / dil d ε ≤ K * ε^(1/6 : ℝ) := by
  obtain ⟨b,hb,h⟩ := dilation_bounds
  obtain ⟨_,_,hs⟩ := switch_bounds
  have hc := uniformConstant_pos
  refine ⟨uniformConstant / b,div_pos hc hb,?_⟩
  intro ε hε hu d
  have hp := dim_pos d
  have lo := (h d ε hε hu).2.2.1
  have hi := (hs d ε hε hu).2.2
  have hd : 0 < b * (d.val : ℝ)^2 / Real.sqrt ε := by positivity
  refine ⟨hd.trans_le lo,(div_le_div₀ (by positivity) hi hd lo).trans_eq ?_⟩
  rw [Real.sqrt_eq_rpow,show (1/6 : ℝ) = 1/2 - 1/3 by norm_num,Real.rpow_sub hε]
  field_simp

/-- The set is nonempty, bounded, and the same bound holds at its supremum. -/
theorem ratio_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      BddAbove (Set.range (fun d : Dimension => sw d ε / dil d ε)) ∧
      0 ≤ ratio ε ∧ ratio ε ≤ K * ε^(1/6 : ℝ) := by
  obtain ⟨K,hK,h⟩ := dimension_ratios
  refine ⟨K,hK,?_⟩
  intro ε hε hu
  have hu' (d : Dimension) := (h ε hε hu d).2
  have hb : BddAbove (Set.range (fun d : Dimension => sw d ε / dil d ε)) := by
    refine ⟨K * ε^(1/6 : ℝ),?_⟩
    rintro _ ⟨d,rfl⟩
    exact hu' d
  let d : Dimension := ⟨2,le_rfl⟩
  exact ⟨hb,(div_nonneg (sw_nonneg d ε) (dil_nonneg d ε)).trans (le_ciSup hb d),
    ciSup_le hu'⟩

theorem uniform_ratio : ratio =O[𝓝[>] (0 : ℝ)] fun ε => ε^(1/6 : ℝ) := by
  obtain ⟨K,_,h⟩ := ratio_bound
  apply IsBigO.of_bound K
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1/4 by norm_num)] with ε hε
  obtain ⟨_,hn,hu⟩ := h ε hε.1 hε.2
  rwa [Real.norm_of_nonneg hn, Real.norm_of_nonneg (Real.rpow_nonneg hε.1.le _)]

end QuantumSwitch.Accuracy.Separation
