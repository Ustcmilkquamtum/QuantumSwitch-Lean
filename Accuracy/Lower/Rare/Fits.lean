import Accuracy.Lower.Rare.Rounding

/-! # The rounded choices satisfy the degree, width and tail conditions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Choice.Rounded

open QuantumSwitch.Paper.Lower.Environment (Wide)

variable {k r m j n : ℕ} {S : Choice} (h : S.Rounded k r m j)
include h

theorem m_over_r : (m:ℝ)/r ≤ 66*S.γ/S.δ*k := by
  have hg := S.hg
  have hd := S.hd
  rw [div_le_iff₀ h.r_pos]
  calc
    _ ≤ 33*S.γ*(k:ℝ)^2 := h.mhi
    _ = 66*S.γ/S.δ*k * (S.δ*k/2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.rlo (by positivity)

theorem degree : Haar.degreeCost (k*r) m m ≤ S.δ := by
  have hk := h.k_pos
  have hq : (m:ℝ)/(k*r) ≤ S.δ/4 := by
    rw [mul_comm (k:ℝ),← div_div]
    exact (div_le_iff₀ (by positivity)).mpr
      (h.m_over_r.trans (mul_le_mul_of_nonneg_right S.ratio (by positivity)))
  have hp : 0 ≤ (m:ℝ)/(k*r) := by positivity
  have hx : (m:ℝ)/(k*r) ≤ 1 := by linarith only [hq,S.hd']
  have hs := pow_le_of_le_one hp hx (by decide : (2:ℕ) ≠ 0)
  unfold Haar.degreeCost
  rw [Nat.cast_mul,add_div,← sq,← div_pow]
  linarith only [hs,hq,S.hd]

theorem width : Wide rowCap m r (j+1) := by
  have hg := S.hg
  have ht := tau_pos
  have hs : Real.sqrt m ≤ Real.sqrt (33*S.γ)*k := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,h.mhi⟩
  unfold Wide
  rw [Nat.cast_add,Nat.cast_one]
  have hx : 0 ≤ 64 * (rowCap + 1) := by norm_num [rowCap]
  calc
    _ ≤ 64 * (rowCap+1) * (Real.sqrt (33*S.γ)*k + 66*S.γ/S.δ*k) :=
      mul_le_mul_of_nonneg_left (add_le_add hs h.m_over_r) hx
    _ = 64 * (rowCap+1) * (Real.sqrt (33*S.γ) + 66*S.γ/S.δ)*k := by ring
    _ ≤ tau*S.δ/2*k := mul_le_mul_of_nonneg_right S.wide (by positivity)
    _ ≤ tau*r := by linarith only [mul_le_mul_of_nonneg_left h.rlo ht.le]
    _ ≤ _ := h.next

theorem all_tails {P : Probability} (hn : (n:ℝ) ≤ 2*(k:ℝ)^4) (hp : S.γ ≤ P.p*k^2) :
    Tails k n r m j P := by
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by have := h.r_ge; omega)
  have h₀ : S.θ ≤ 1/2 := min_le_left _ _
  have h₁ : S.θ ≤ S.γ := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : S.θ ≤ tau*S.δ/8 := (min_le_right _ _).trans (min_le_right _ _)
  refine tails_of_decay h.large.hk hr hn S.hg hp ?_ ?_ ?_ h.large.tail
  · linarith only [h₀]
  · have hk : (k:ℝ) ≤ (k:ℝ)^2 := le_self_pow₀ h.large.hk (by decide)
    have hx := mul_le_mul_of_nonneg_left hk S.hg.le
    have hy := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) k)
    linarith only [hx,hy,h.mlo,mul_nonneg S.hg.le (sq_nonneg (k:ℝ))]
  · linarith only [h.jlo,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) k)]

end QuantumSwitch.Accuracy.Lower.Rare.Choice.Rounded
