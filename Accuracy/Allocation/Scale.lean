import Accuracy.Allocation.Closure

/-! # Dimension and parameter choices in the regime M ≥ N -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation

def k (d : ℕ) : ℕ := (d-1)/5

theorem cells_card (n : ℕ) : Fintype.card (Cells (Fin n)) = 5*n+1 := by
  unfold Cells Color
  simp
  omega

def layout (T : Register) (h : 1 ≤ Fintype.card T) : Layout (Fin (k (Fintype.card T))) T :=
  ⟨Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [cells_card]
    unfold k
    omega))⟩

variable {d : ℕ} {m n b p ε : ℝ}

theorem k_large (hd : 5000001 ≤ d) : 1000000 ≤ k d := by
  unfold k
  omega

theorem sector_dim (d : ℕ) : dim (Fin (k d)) = (k d:ℝ)^2 := by
  simp [dim,Pair,sq]

theorem sector_lower (hd : 5000001 ≤ d) : 1000000000000 ≤ dim (Fin (k d)) := by
  rw [sector_dim]
  have hh : 1000000 ≤ (k d:ℝ) := by exact_mod_cast k_large hd
  nlinarith

theorem sector_le (d : ℕ) : dim (Fin (k d)) ≤ (d:ℝ)^2 := by
  rw [sector_dim]
  have hh : k d ≤ d := by unfold k; omega
  gcongr

theorem dim_le_sector (hd : 5000001 ≤ d) : (d:ℝ)^2 ≤ 100 * dim (Fin (k d)) := by
  rw [sector_dim]
  have hh : (d:ℝ) ≤ 10 * (k d:ℝ) := by
    exact_mod_cast (show d ≤ 10 * k d by unfold k; omega)
  convert pow_le_pow_left₀ (Nat.cast_nonneg d) hh 2 using 1
  ring

def weight (m n : ℝ) := γ * n / max m n

theorem weight_pos (m : ℝ) (hn : 0 < n) : 0 < weight m n := by
  exact div_pos (mul_pos γ_pos hn) (lt_max_of_lt_right hn)

theorem weight_le (m : ℝ) (hn : 0 < n) : weight m n ≤ 1/4 := by
  refine le_trans (b := γ) ?_ γ_small
  rw [weight,div_le_iff₀ (lt_max_of_lt_right hn)]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) γ_pos.le

theorem mul_weight (m : ℝ) (hn : 0 < n) : m * weight m n ≤ γ * n := by
  refine (mul_le_mul_of_nonneg_right (le_max_left m n) (weight_pos m hn).le).trans_eq ?_
  rw [weight,mul_div_cancel₀ _ (lt_max_of_lt_right hn).ne']

theorem small_product (he : 0 ≤ ε) (he' : ε ≤ 1/4) (hn : 0 ≤ n)
    (hp : p ≤ 1/4) (h : n * Real.sqrt ε ≤ γ * p) : n * ε ≤ 1 := by
  have hs : ε ≤ Real.sqrt ε := by
    nlinarith [Real.sq_sqrt he,Real.sqrt_nonneg ε]
  exact (mul_le_mul_of_nonneg_left hs hn).trans (h.trans
    ((mul_le_mul_of_nonneg_left hp γ_pos.le).trans (by linarith [γ_small])))

def largeRate (b : ℝ) := γ^2 * min 1 (b/2) / 100

theorem largeRate_pos (hb : 0 < b) : 0 < largeRate b := by
  unfold largeRate
  have := γ_pos
  positivity

theorem combine (hb : 0 < b) (hd : 5000001 ≤ d)
    (hn : 0 ≤ n) (ho : n ≤ m) (hq : b * (d:ℝ)^2 ≤ m+n)
    (hw : γ * weight m (dim (Fin (k d))) ≤ n * Real.sqrt ε) :
    largeRate b * (d:ℝ)^2 ≤ m * n * Real.sqrt ε := by
  let a := dim (Fin (k d))
  have ha : 0 < a := by unfold a; linarith [sector_lower hd]
  have ht : γ^2 * a ≤ max m a * (n * Real.sqrt ε) := by
    change γ * (γ * a / max m a) ≤ _ at hw
    rw [← mul_div_assoc,div_le_iff₀' (lt_max_of_lt_right ha)] at hw
    rw [sq,mul_assoc]
    exact hw
  have hq' : min 1 (b/2) * max m a ≤ m := by
    have hh : b * a ≤ m + n := (mul_le_mul_of_nonneg_left (sector_le d) hb.le).trans hq
    rcases max_choice m a with h | h
    · rw [h]
      exact mul_le_of_le_one_left (hn.trans ho) (min_le_left _ _)
    · rw [h]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le).trans (by linarith)
  have hl : largeRate b * (d:ℝ)^2 ≤ min 1 (b/2) * (γ^2 * a) := by
    refine (mul_le_mul_of_nonneg_left (dim_le_sector hd) (largeRate_pos hb).le).trans_eq ?_
    unfold largeRate a
    ring
  refine (hl.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans ?_
  rw [← mul_assoc,mul_assoc m]
  exact mul_le_mul_of_nonneg_right hq' (by positivity)

end QuantumSwitch.Accuracy.Allocation
