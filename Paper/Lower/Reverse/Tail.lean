import QuantumSwitch.Young.Trace
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A fourth-power tail estimate at the first-row cutoff 32d
-/

namespace QuantumSwitch.Paper.Lower.Reverse

noncomputable section

open Young QIT Matrix

/-- A fully discrete substitute for the exponential estimate.
Compare k! to the central binomial coefficient, thereby obtaining
kᵏ * C(n,k) ≤ (4n)ᵏ without real logarithms. -/
theorem scaled_choose (n k : ℕ) : k ^ k * n.choose k ≤ (4 * n) ^ k := by
  have h₁ : k ^ k ≤ k.factorial * 4 ^ k := by
    calc
      _ ≤ (2*k + 1 - k) ^ k := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2*k).descFactorial k := Nat.pow_sub_le_descFactorial _ _
      _ = k.factorial * (2*k).choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
      _ ≤ k.factorial * 2 ^ (2*k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ = _ := by rw [pow_mul]; rfl
  have h₂ : k.factorial * n.choose k ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  calc
    _ ≤ k.factorial * 4 ^ k * n.choose k := Nat.mul_le_mul_right _ h₁
    _ = 4 ^ k * (k.factorial * n.choose k) := by ring
    _ ≤ 4 ^ k * n ^ k := Nat.mul_le_mul_left _ h₂
    _ = _ := by rw [mul_pow]

theorem choose_tail (m d k : ℕ) (hm : m ≤ d^2) (hk : 32*d < k) :
    2 ^ k * (m.choose k * (d+k-1).choose k) ≤ d ^ k := by
  have h : (d+k-1).choose k ≤ 4 ^ k := by
    calc
      _ ≤ 2 ^ (d+k-1) := Nat.choose_le_two_pow _ _
      _ ≤ 2 ^ (2*k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_mul]; rfl
  have hs : 2 * (4 * m) * 4 ≤ k * d := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k ^ k from pow_pos (by omega) _)
  calc
    _ = 2 ^ k * (k ^ k * m.choose k) * (d+k-1).choose k := by ring
    _ ≤ 2 ^ k * (4 * m) ^ k * 4 ^ k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (scaled_choose _ _)) h
    _ = (2 * (4*m) * 4) ^ k := by simp only [mul_pow]
    _ ≤ (k*d) ^ k := Nat.pow_le_pow_left hs _
    _ = _ := by rw [mul_pow]

theorem choose_fourth (m d k : ℕ) (hm : m ≤ d^2) (hk : 32*d < k) :
    d ^ 4 * (m.choose k * (d+k-1).choose k * d ^ (m-k)) ≤ d ^ m := by
  by_cases h : k ≤ m
  · have hd : d ≤ 2 ^ d := by
      clear h hm hk
      induction d with
      | zero => decide
      | succ i ih =>
        rw [pow_succ]
        have : 0 < 2 ^ i := by positivity
        omega
    have h₁ : d ^ 4 ≤ 2 ^ k := by
      calc
        _ ≤ (2 ^ d) ^ 4 := Nat.pow_le_pow_left hd _
        _ = 2 ^ (d*4) := by rw [pow_mul]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← mul_assoc]
    calc
      _ ≤ 2 ^ k * (m.choose k * (d+k-1).choose k) * d ^ (m-k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)
      _ ≤ d ^ k * d ^ (m-k) := Nat.mul_le_mul_right _ (choose_tail m d k hm hk)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le h]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

theorem trace_fourth (T : Type) [Fintype T] [DecidableEq T] (m : ℕ)
    (hm : m ≤ Fintype.card T ^ 2) :
    (Fintype.card T : ℝ) ^ 4 * ‖(1 - rowCut T m (32 * Fintype.card T)).trace‖ ≤
      (Fintype.card T : ℝ) ^ m := by
  refine (mul_le_mul_of_nonneg_left (row_trace T m _) (by positivity)).trans ?_
  exact_mod_cast choose_fourth m (Fintype.card T) (32 * Fintype.card T + 1) hm (Nat.lt_succ_self _)

end

end QuantumSwitch.Paper.Lower.Reverse
