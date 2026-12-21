import Accuracy.Optimal.Moments.PayScale

/-! # Uniform decay of the discarded first-row contribution -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

theorem load_full (hL : Real.sqrt k ≤ load q k) : 1 ≤ load q k :=
  (Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.one_le (n := k))).trans hL

/-- This is the only lower cutoff needed to pay for the discarded
records. It covers both the logarithmic range of the lemma and the
square-root range used in the high-precision application. -/
def SufficientLoad (k q : ℕ) : Prop := 1 ≤ load q k ∧ (k:ℝ) ≤ Real.exp (load q k)^2

theorem sufficient_sqrt (hL : Real.sqrt k ≤ load q k) : SufficientLoad k q := by
  refine ⟨load_full hL,?_⟩
  have ht := hL.trans (show load q k ≤ Real.exp (load q k) by
    linarith only [Real.add_one_le_exp (load q k)])
  simpa [Real.sq_sqrt] using pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2

omit [NeZero k] in
theorem sufficient_log (hk : ⌈Real.exp 1⌉₊ ≤ k)
    (hL : Real.log (2*k)^2 ≤ load q k) : SufficientLoad k q := by
  have h₁ : Real.exp 1 ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have h₂ : (k:ℝ) ≤ 2*k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₃ : 0 < 2*(k:ℝ) := (Real.exp_pos 1).trans_le (h₁.trans h₂)
  have hu := (Real.le_log_iff_exp_le h₃).mpr (h₁.trans h₂)
  have hv := (le_self_pow₀ hu (by decide : (2:ℕ) ≠ 0)).trans hL
  have he := (Real.log_le_iff_le_exp h₃).mp hv
  exact ⟨hu.trans hv,h₂.trans (he.trans (le_self_pow₀
    (Real.one_le_exp_iff.mpr (zero_le_one.trans (hu.trans hv))) (by decide)))⟩

omit [NeZero k] in
theorem cut_small (hL : SufficientLoad k q) (hm : 7*(m+1)+2 ≤ k) :
    ((k:ℝ)*q)^(m+1) * load q k ^2 * Real.exp (-(k*load q k)) ≤ 1 := by
  let T := load q k
  let E := Real.exp T
  have ht : 0 ≤ T := zero_le_one.trans hL.1
  have he : T ≤ E := by unfold E; linarith only [Real.add_one_le_exp T]
  have he' : 1 ≤ E := hL.1.trans he
  have hk : (k:ℝ) ≤ E^2 := hL.2
  have : NeZero k := ⟨by omega⟩
  have hq : (k:ℝ)*q ≤ E^7 := by
    rw [← load_id (k := k) q]
    change (k:ℝ)*((k:ℝ)^2*T) ≤ _
    exact (mul_le_mul hk (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2)
      he ht (sq_nonneg _)) (by positivity) (sq_nonneg _)).trans_eq (by ring)
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _),Real.exp_nat_mul]
  calc
    _ ≤ (E^7)^(m+1)*E^2 := mul_le_mul (pow_le_pow_left₀ (by positivity) hq _)
      (pow_le_pow_left₀ ht he _) (sq_nonneg _) (by positivity)
    _ = E^(7*(m+1)+2) := by rw [← pow_mul,← pow_add]
    _ ≤ E^k := pow_le_pow_right₀ he' hm

omit [NeZero k] in
theorem level_cost (ha : 1 ≤ A) (hL : SufficientLoad k q) (hm : 7*(m+1)+2 ≤ k) :
    levelPrice k q m * (coverPrice A*q*load q k^2*Real.exp (-(k*load q k))) ≤
      6*coverPrice A*(q:ℝ)^2 := by
  have hc := coverPrice_pos ha
  have h := mul_le_mul_of_nonneg_left (cut_small hL hm)
    (show 0 ≤ 6*coverPrice A*(q:ℝ)^2 by positivity)
  rw [mul_one,pow_succ] at h
  exact le_trans (le_of_eq (by unfold levelPrice; ring)) h

end QuantumSwitch.Accuracy.Optimal.Moments
