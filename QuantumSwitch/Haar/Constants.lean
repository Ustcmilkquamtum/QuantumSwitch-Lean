import QuantumSwitch.Haar.TwoOrders
import QuantumSwitch.Haar.Orders

/-! # Normalizations for the spectral and residual terms -/

open Matrix Finset
noncomputable section
namespace QuantumSwitch.Haar

def degreeCost (D N M : ℕ) : ℝ :=
  (N + (M:ℝ))/D + (N:ℝ)*M/(D:ℝ)^2

theorem correction_le (D N M : ℕ) :
    correction D N M ≤ bernC^2 * degreeCost D N M := by
  have h : 1 ≤ bernC := by unfold bernC; nlinarith [sq_nonneg (Real.exp 1)]
  have hh : bernC ≤ bernC^2 := le_self_pow₀ h (by decide)
  unfold correction degreeCost
  rw [mul_add (bernC^2),← mul_div_assoc,← mul_div_assoc,← mul_assoc (bernC^2)]
  gcongr

def errorConst (C : ℝ) : ℝ := 2 * (C+1) + bernC^4 * C

theorem errorConst_pos {C : ℝ} (h : 0 ≤ C) : 0 < errorConst C := by
  unfold errorConst
  positivity

theorem residual_scale {k r A B C : ℝ} (hk : 0 < k) (hr : 2 ≤ r) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (ha : A ≤ C) :
    r^2/k * (r * (A+1) * B / (k*r-k)) ≤ 2*(C+1)*B*(r/k)^2 := by
  have h₀ : 0 < r := by linarith
  have h₁ : 0 < k*r - k := by nlinarith
  have h₂ : k*r/2 ≤ k*r-k := by nlinarith
  calc
    _ ≤ r^2/k * (r * (C+1) * B / (k*r/2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (div_le_div_of_nonneg_right ?_ h₁.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) h₂)
      gcongr
    _ = _ := by field_simp

variable {K R : Type} [Fintype K] [DecidableEq K] [Nonempty K]
  [Fintype R] [DecidableEq R] [Nonempty R] {ι : K ↪ K × R} {B C : ℝ}

structure OrbitBounds (ι : K ↪ K × R) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  block : meanBlock ι ≤ C
  paired : (Fintype.card R:ℝ)^2 / Fintype.card K * meanCap ι ≤ C

theorem OrbitBounds.scale (h : OrbitBounds ι C) (hr : 2 ≤ Fintype.card R)
    (hB : 0 ≤ B) (N M : ℕ) :
    ‖factor K R‖^2 * mismatch ι N M B ≤
      errorConst C * B * (((Fintype.card R:ℝ)/Fintype.card K)^2 +
        degreeCost (Fintype.card (K × R)) N M ^ 2) := by
  have hC := h.nonneg
  have hk : 0 < (Fintype.card K:ℝ) := by positivity
  have h₁ := residual_scale hk (by exact_mod_cast hr : 2 ≤ (Fintype.card R:ℝ)) hB hC h.block
  have h₂ := mul_le_mul_of_nonneg_right h.paired hB
  have hc := correction_le (Fintype.card (K × R)) N M
  have hn := correction_nonneg (Fintype.card (K × R)) N M
  rw [factor_sq,mismatch,mul_add]
  refine le_trans (add_le_add ?_ ?_) (le_of_eq (mul_add _ _ _).symm)
  · rw [gap,Fintype.card_prod,Nat.cast_mul]
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ bernC^4*C)) hB)
      (sq_nonneg _))
  rw [← mul_assoc,mul_comm _ (correction _ _ _ ^ 2),mul_assoc,← mul_assoc _ _ B]
  calc
    _ ≤ (bernC^2 * degreeCost (Fintype.card (K × R)) N M)^2 * (C * B) := by
      exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hc 2) (by positivity))
    _ = bernC^4 * C * B * degreeCost (Fintype.card (K × R)) N M ^ 2 := by ring
    _ ≤ _ := by
      unfold errorConst
      gcongr
      exact le_add_of_nonneg_left (by positivity)

end QuantumSwitch.Haar
