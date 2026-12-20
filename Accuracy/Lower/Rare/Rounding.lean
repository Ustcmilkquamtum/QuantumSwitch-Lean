import Accuracy.Lower.Rare.TailBudget

/-!
# Rounding the dimensions, activation cutoff and environmental window
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Filter

variable {k r m j : ℕ}

namespace Choice

variable (S : Choice)

def θ : ℝ := min (1/2) (min S.γ (tau*S.δ/8))

theorem θ_pos : 0 < S.θ := by
  have hd := S.hd
  have hg := S.hg
  have ht := tau_pos
  unfold θ
  positivity

structure Large (k : ℕ) : Prop where
  hk : 1 ≤ (k:ℝ)
  hr : 2000 ≤ S.δ * k
  hm : 1 ≤ S.γ * k
  hj : 4 ≤ tau * S.δ * k
  tail : 10^10 * (k:ℝ)^20 * decay S.θ k ≤ slack * S.γ^2

private theorem large_product {x : ℝ} (h : 0 < x) (b : ℝ) :
    ∀ᶠ k : ℕ in atTop, b ≤ x*k := by
  filter_upwards [eventually_ge_atTop ⌈b / x⌉₊] with k hk
  rw [mul_comm,← div_le_iff₀ h]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)

theorem eventually_large : ∀ᶠ k in atTop, S.Large k := by
  filter_upwards [eventually_ge_atTop 1,large_product S.hd 2000,large_product S.hg 1,
    large_product (mul_pos tau_pos S.hd) 4,decay_eventually S.hg S.θ_pos]
    with k hk hr hm hj ht
  exact ⟨by exact_mod_cast hk,hr,hm,hj,ht⟩

structure Rounded (k r m j : ℕ) : Prop where
  large : S.Large k
  rlo : S.δ * k / 2 ≤ r
  rhi : (r:ℝ) ≤ S.δ * k
  mlo : 32*S.γ * (k:ℝ)^2 ≤ m
  mhi : (m:ℝ) ≤ 33*S.γ * (k:ℝ)^2
  jlo : tau * S.δ * k / 4 ≤ j
  jhi : (j:ℝ) ≤ tau*r
  next : tau*r ≤ (j:ℝ)+1

theorem round (h : S.Large k) :
    ∃ r m j, S.Rounded k r m j := by
  let r := ⌊S.δ*k⌋₊
  let m := ⌈32*S.γ * (k:ℝ)^2⌉₊
  let j := ⌊tau*r⌋₊
  have hd := S.hd
  have hg := S.hg
  have ht := tau_pos
  have hr : S.δ*k/2 ≤ r := by
    have hf : S.δ*k < (r:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hf,h.hr]
  have hm : 1 ≤ S.γ * (k:ℝ)^2 := by
    simpa only [sq,← mul_assoc,one_mul] using
      mul_le_mul h.hm h.hk zero_le_one (by positivity)
  have hj : tau*r ≤ (j:ℝ)+1 := (Nat.lt_floor_add_one _).le
  refine ⟨r,m,j,h,hr,Nat.floor_le (by positivity),Nat.le_ceil _,?_,?_,
    Nat.floor_le (by positivity),hj⟩
  · have hf : (m:ℝ) < 32*S.γ * (k:ℝ)^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hf,hm]
  · linarith only [hj,h.hj,mul_le_mul_of_nonneg_left hr ht.le]

namespace Rounded

variable {S : Choice} (h : S.Rounded k r m j)
include h

theorem k_pos : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith only [h.large.hk])

theorem r_ge : 1000 ≤ r := by
  exact_mod_cast (show (1000:ℝ) ≤ r by linarith only [h.rlo,h.large.hr])

theorem r_pos : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by have := h.r_ge; omega)

theorem r_le : r ≤ k := by
  exact_mod_cast h.rhi.trans (mul_le_of_le_one_left (by positivity)
    (show S.δ ≤ 1 by linarith only [S.hd']))

theorem m_pos : 0 < m := by
  have hk := h.k_pos
  have hg := S.hg
  exact_mod_cast (show (0:ℝ) < m from lt_of_lt_of_le (by positivity) h.mlo)

theorem m_le : m ≤ k^2 := by
  have hg : 33*S.γ ≤ 1 :=
    (mul_le_mul_of_nonneg_left S.hg' (by norm_num : (0:ℝ) ≤ 33)).trans (by norm_num [slack])
  exact_mod_cast h.mhi.trans (mul_le_of_le_one_left (sq_nonneg _) hg)

theorem r_ratio : (r:ℝ)/k ≤ S.δ := (div_le_iff₀ (by have := h.k_pos; positivity)).mpr h.rhi

theorem m_ratio : (m:ℝ)/(k:ℝ)^2 ≤ 33*slack := by
  have hk := h.k_pos
  refine (div_le_iff₀ (by positivity)).mpr (h.mhi.trans ?_)
  gcongr
  exact S.hg'

theorem j_ratio : (j:ℝ)/r ≤ tau := (div_le_iff₀ h.r_pos).mpr h.jhi

end Rounded
end Choice
end QuantumSwitch.Accuracy.Lower.Rare
