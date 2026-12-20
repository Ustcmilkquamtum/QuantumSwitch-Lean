import Accuracy.Lower.Encoded.Strength

/-!
# Program-supply failure probability

The recursion stops counting successes as soon as the bank is full.
The moment at one half gives an exponential bound uniform in p.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

def miss (P : Probability) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | 0, _+1 => 1
  | n+1, m+1 => P.p * miss P n m + (1-P.p) * miss P n (m+1)

theorem miss_range (P : Probability) (n m : ℕ) : miss P n m ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing m with
  | zero => cases m <;> simp [miss]
  | succ n ih =>
    cases m with
    | zero => simp [miss]
    | succ m =>
      rw [miss,Set.mem_Icc]
      have hp := P.nonneg
      have hq := sub_nonneg.mpr P.le_one
      exact ⟨add_nonneg (mul_nonneg hp (ih m).1) (mul_nonneg hq (ih (m+1)).1),
        (add_le_add (mul_le_of_le_one_right hp (ih m).2)
          (mul_le_of_le_one_right hq (ih (m+1)).2)).trans_eq (by ring)⟩

theorem miss_moment (P : Probability) (n m : ℕ) :
    miss P n m ≤ (1-P.p/2)^n * 2^m := by
  have hp := P.nonneg
  have hq := sub_nonneg.mpr P.le_one
  have hr : 0 ≤ 1-P.p/2 := by linarith
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => norm_num [miss]
    | succ m => rw [miss,pow_zero,one_mul]; exact one_le_pow₀ (by norm_num)
  | succ n ih =>
    cases m with
    | zero => rw [miss]; positivity
    | succ m =>
      rw [miss]
      exact (add_le_add (mul_le_mul_of_nonneg_left (ih m) hp)
        (mul_le_mul_of_nonneg_left (ih (m+1)) hq)).trans_eq (by rw [pow_succ,pow_succ]; ring)

def attempts (P : Probability) (m : ℕ) := ⌈2*(m:ℝ)/P.p⌉₊

theorem miss_attempts {P : Probability} (hp : 0 < P.p) (m : ℕ) :
    miss P (attempts P m) m ≤ Real.exp (-(m:ℝ)/8) := by
  have hn : 2*(m:ℝ) ≤ attempts P m * P.p := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hu : 1-P.p/2 ≤ Real.exp (-P.p/2) := by linarith only [Real.add_one_le_exp (-P.p/2)]
  have hv : 2 ≤ Real.exp (7/8) := by
    have h : (1:ℝ)+7/16 ≤ Real.exp (7/16) := by linarith only [Real.add_one_le_exp (7/16)]
    rw [show (7:ℝ)/8 = 7/16+7/16 by ring,Real.exp_add,← sq]
    exact (show (2:ℝ) ≤ (1+7/16)^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h 2)
  have hz : 0 ≤ 1-P.p/2 := by linarith only [P.le_one]
  refine (miss_moment P _ _).trans ((mul_le_mul
    (pow_le_pow_left₀ hz hu (attempts P m)) (pow_le_pow_left₀ (by norm_num) hv m)
    (by positivity) (by positivity)).trans ?_)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [hn]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
