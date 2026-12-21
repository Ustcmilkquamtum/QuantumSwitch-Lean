import Accuracy.Optimal.Join
import Accuracy.Lower.Sharp.Theorem
import Accuracy.Separation.Ratio

/-!
# From the circuit estimates to the operational minima

This file isolates the uses of the old results. It includes the two
directions of the ratio for each d and at the actual supremum.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal

open Separation TwoSided Filter Asymptotics
open scoped Topology

theorem of_experiments (hmod : ModerateEstimate) (hprec : PrecisionEstimate) : UniformLower := by
  refine combine ?_ ?_ hmod hprec
  · refine ⟨4 * Lower.Sharp.qubitConstant, mul_pos (by norm_num) Lower.Sharp.qubitConstant_pos, ?_⟩
    intro d M N ε hd hε hu C hs
    have h := Lower.Sharp.mixed_response_lower hd hs hε.le hu
    have ht := mul_nonneg (sq_nonneg ((M : ℝ)-N))
      (by positivity : 0 ≤ ((M : ℝ)+N)*ε)
    rw [Nat.cast_add]
    linarith only [h,ht]
  · obtain ⟨c,hc,r,hf⟩ := Paper.Lower.quadratic (ε := 1/4) (by norm_num) (by norm_num)
    refine ⟨c,hc,r,?_⟩
    intro d M N ε hd _ hu C hs
    have hcard : Fintype.card (Register.dim d) = d := Fintype.card_fin _
    simpa only [hcard] using hf (.dim d) (by rw [hcard]; exact hd) C (hs.mono hu)

theorem UniformLower.cost (h : UniformLower) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1/4 →
      (⌈c * (d : ℝ)^2 / ε^(1/3 : ℝ)⌉₊ : ℕ∞) ≤ Q (.dim d) ε := by
  obtain ⟨a,ha,hl⟩ := h
  have ht : min 1 a ^ 3 ≤ a :=
    (pow_le_of_le_one (le_min zero_le_one ha.le) (min_le_left _ _)
      (by decide : (3:ℕ) ≠ 0)).trans (min_le_right _ _)
  refine ⟨min 1 a,lt_min zero_lt_one ha,?_⟩
  intro d hd ε hε hu
  apply le_minimumCost_iff.mpr
  rintro _ ⟨M,N,rfl,C,hs⟩
  apply Nat.ceil_le.mpr
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  rw [div_pow,mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hε.le,
    show (1/3 : ℝ) * (↑(3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  exact (div_le_iff₀ hε).mpr
    ((mul_le_mul_of_nonneg_right ht (by positivity)).trans (hl hd hε hu C hs))

theorem UniformLower.bounds (h : UniformLower) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : Dimension, ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      Q (target d) ε ≠ ⊤ ∧
      c * (d.val : ℝ)^2 / ε^(1/3 : ℝ) ≤ sw d ε ∧
      sw d ε ≤ uniformConstant * (d.val : ℝ)^2 / ε^(1/3 : ℝ) := by
  obtain ⟨c,hc,hl⟩ := h.cost
  refine ⟨c,hc,?_⟩
  intro d ε hε hu
  obtain ⟨q,hq,hb⟩ := Q_bound (target d) (by rw [card]; exact d.property) hε hu
  rw [card] at hb
  have ht := Nat.ceil_le.mp (ENat.natCast_le_natCast.mp
    ((hl d.val d.property ε hε hu).trans_eq hq))
  simp only [sw,hq,ENat.toNat_natCast]
  exact ⟨by simp,ht,hb⟩

theorem UniformLower.pointwise (h : UniformLower) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ d : Dimension, ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      Q (target d) ε ≠ ⊤ ∧ D (target d) ε ≠ ⊤ ∧ 0 < dil d ε ∧
      a * ε^(1/6 : ℝ) ≤ sw d ε / dil d ε ∧ sw d ε / dil d ε ≤ b * ε^(1/6 : ℝ) := by
  obtain ⟨c,hc,hl⟩ := h.bounds
  obtain ⟨_,_,hd⟩ := dilation_bounds
  obtain ⟨b,hb,hu⟩ := dimension_ratios
  have hp : 0 < Real.pi + 2 := by positivity
  refine ⟨c/(Real.pi+2),b,div_pos hc hp,hb,?_⟩
  intro d ε hε he
  have hx := dim_pos d
  obtain ⟨hs,lo,_⟩ := hl d ε hε he
  obtain ⟨hf,_,_,hi,_⟩ := hd d ε hε he
  obtain ⟨hpos,hr⟩ := hu ε hε he d
  refine ⟨hs,hf,hpos,?_,hr⟩
  have hn : 0 ≤ sw d ε := sw_nonneg d ε
  apply le_trans _ (div_le_div₀ hn lo hpos hi)
  rw [Real.sqrt_eq_rpow, show (1/6 : ℝ) = 1/2 - 1/3 by norm_num, Real.rpow_sub hε]
  apply le_of_eq
  field_simp

theorem UniformLower.supremum (h : UniformLower) :
    ratio =Θ[𝓝[>] (0 : ℝ)] fun ε => ε^(1/6 : ℝ) := by
  obtain ⟨a,_,ha,_,hl⟩ := h.pointwise
  obtain ⟨_,_,ht⟩ := ratio_bound
  refine ⟨uniform_ratio,?_⟩
  apply IsBigO.of_bound a⁻¹
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1/4 by norm_num)] with ε hε
  obtain ⟨hb,hn,_⟩ := ht ε hε.1 hε.2
  rw [Real.norm_of_nonneg hn,Real.norm_of_nonneg (Real.rpow_nonneg hε.1.le _),
    le_inv_mul_iff₀ ha]
  let d : Dimension := ⟨2,le_rfl⟩
  exact (hl d ε hε.1 hε.2).2.2.2.1.trans (le_ciSup hb d)

end QuantumSwitch.Accuracy.Optimal
