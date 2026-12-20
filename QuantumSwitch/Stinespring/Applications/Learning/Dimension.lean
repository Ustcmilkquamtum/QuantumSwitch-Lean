import QuantumSwitch.Circuits.Basic

/-!
# Locating the embedded factor and controlling the additive query

The largest dyadic m with m² ≤ k satisfies k < 4m² and divides the
ambient dyadic dimension. The comparison with a switch circuit costs
one extra query, which is absorbed by a uniform threshold on k.
-/

namespace QuantumSwitch.Learning

noncomputable section

theorem dyadic {k n : ℕ} (hk : 1 ≤ k) (hd : k ≤ (2 ^ n) ^ 2) :
    ∃ r ≤ n, (2 ^ r) ^ 2 ≤ k ∧ k < 4 * (2 ^ r) ^ 2 := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,?_,?_⟩ <;> norm_num at * <;> omega
  | succ n ih =>
    rcases hd.eq_or_lt with e|he
    · refine ⟨n+1, le_rfl, e.ge, ?_⟩
      omega
    by_cases h : k ≤ (2 ^ n) ^ 2
    · obtain ⟨r,hr,h₁,h₂⟩ := ih h
      exact ⟨r, Nat.le_succ_of_le hr,h₁,h₂⟩
    refine ⟨n, Nat.le_succ _, Nat.le_of_not_ge h, ?_⟩
    simpa only [pow_succ 2 n, mul_pow, show 2^2 = (4 : ℕ) by decide,
      mul_comm _ 4] using he

abbrev block (r : ℕ) := Register.dim (2 ^ r)

theorem block_size (r : ℕ) : Fintype.card (block r) = 2 ^ r :=
  Fintype.card_fin _

theorem total_size {r n : ℕ} (hr : r ≤ n) :
    Fintype.card ((block r).tensor (block (n-r))) = 2 ^ n := by
  change Fintype.card (block r × block (n-r)) = _
  rw [Fintype.card_prod, block_size, block_size, ← pow_add, Nat.add_sub_of_le hr]

def cutoff (c : ℝ) (d₀ : ℕ) := max (4 * d₀ ^ 2) ⌈8 / c⌉₊

theorem above_cutoff {c : ℝ} {d₀ k m : ℕ} (hk : cutoff c d₀ ≤ k)
    (hm : k ≤ 4 * m ^ 2) : d₀ ≤ m := by
  have h : 4 * d₀ ^ 2 ≤ k := (le_max_left _ _).trans hk
  by_contra! hn
  have ht := Nat.pow_lt_pow_left hn (show 2 ≠ 0 by decide)
  omega

theorem absorb_one {c : ℝ} {d₀ k m q : ℕ} (hc : 0 < c)
    (hk : cutoff c d₀ ≤ k) (hm : k ≤ 4 * m ^ 2) (hb : c * (m : ℝ) ^ 2 ≤ ↑(q+1 : ℕ)) :
    c / 8 * k ≤ (q : ℝ) := by
  have hl : 8 / c ≤ (k : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans hk))
  have hg := (div_le_iff₀ hc).mp hl
  have ht : (k : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by exact_mod_cast hm
  rw [Nat.cast_add, Nat.cast_one] at hb
  linarith [mul_le_mul_of_nonneg_left ht hc.le]

end

end QuantumSwitch.Learning
