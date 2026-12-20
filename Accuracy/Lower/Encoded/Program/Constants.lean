import Accuracy.Lower.Encoded.Program.Tail

/-!
# Uniform choice of row cutoff and exponential constants
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace Ports

open QuantumSwitch.Paper.Lower.Environment

def scale (α : ℝ) : ℕ := ⌈128 * (Real.sqrt (α+1) + (α+1)) + 2⌉₊

def budget (α : ℝ) : ℝ := (α⁻¹ * (1 + (scale α : ℝ)))^2

variable {α : ℝ} (ha : 0 < α) {k : ℕ} [NeZero k]
include ha

theorem scale_large : 2 ≤ scale α := by
  have h : (2:ℝ) ≤ (scale α:ℝ) := by
    unfold scale
    exact le_trans (le_add_of_nonneg_left (by positivity)) (Nat.le_ceil _)
  exact_mod_cast h

theorem budget_pos : 0 < budget α := by unfold budget; positivity

theorem scale_wide (k : ℕ) [NeZero k] :
    Wide 1 ⌈α*(k:ℝ)^2⌉₊ k (scale α*k+1) := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hn : 0 < (k:ℝ) := zero_lt_one.trans_le hk
  let m := ⌈α*(k:ℝ)^2⌉₊
  have hm : (m:ℝ) ≤ (α+1)*(k:ℝ)^2 := by
    have ht : (m:ℝ) < α*(k:ℝ)^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith only [ht,one_le_pow₀ hk (n := 2)]
  have hs := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hn.le] at hs
  have hd : (m:ℝ)/k ≤ (α+1)*k := (div_le_iff₀ hn).mpr (by nlinarith only [hm])
  have h₀ : 128 * (Real.sqrt (α+1) + (α+1)) + 2 ≤ (scale α:ℝ) := Nat.le_ceil _
  rw [Wide,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  change 64*(1+1) * (Real.sqrt (m:ℝ) + (m:ℝ)/k) ≤ _
  linarith only [hs,hd,mul_le_mul_of_nonneg_right h₀ hn.le,hn]

theorem scale_budget (k : ℕ) [NeZero k] :
    (((k:ℝ)^2 / (⌈α*(k:ℝ)^2⌉₊ : ℝ)) * (1 + ((scale α*k : ℕ) : ℝ)/k))^2 ≤ budget α := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hm : α*(k:ℝ)^2 ≤ (⌈α*(k:ℝ)^2⌉₊ : ℝ) := Nat.le_ceil _
  have hn : 0 < (⌈α*(k:ℝ)^2⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) hm
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ hk.ne',budget]
  apply pow_le_pow_left₀ (by positivity) _ _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← one_div, div_le_div_iff₀ hn ha,mul_comm _ α,one_mul]
  exact hm

omit ha in
theorem exponential (k : ℕ) :
    2*(k:ℝ)^2*((k:ℝ)^2*(2*(1/2:ℝ)^k)) ≤
      24576 * Real.exp (-(1/4:ℝ)*(k:ℝ)) := by
  have hp : 1/2 ≤ Real.exp (-1/2) := by linarith only [Real.add_one_le_exp (-1/2)]
  have ht := pow_le_pow_left₀ (by norm_num) hp k
  rw [← Real.exp_nat_mul] at ht
  have hg := Real.pow_div_factorial_le_exp ((k:ℝ)/4) (by positivity) 4
  norm_num [Nat.factorial] at hg
  have hb : (k:ℝ)^4 ≤ 6144 * Real.exp ((k:ℝ)/4) := by linarith only [hg]
  calc
    _ = 4 * (k:ℝ)^4 * (1/2:ℝ)^k := by ring
    _ ≤ 4 * (6144 * Real.exp ((k:ℝ)/4)) * Real.exp ((k:ℝ)*(-1/2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) ht (by positivity)
        (by positivity)
    _ = _ := by rw [mul_assoc,mul_assoc,← Real.exp_add]; ring_nf

end Ports

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
