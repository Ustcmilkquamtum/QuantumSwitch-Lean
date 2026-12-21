import Accuracy.Optimal.Moderate.SubsetMass
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.Exponential

/-!
# Summing the successive symmetric compression factors

The recurrence allows any additional classical flags. It also applies
to counting submissions by omitting the symmetric projector.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Finset

def growth (a : ℕ → ℝ) (m r : ℕ) : ℝ := (m.choose r : ℝ) * ∏ i ∈ range r, a i

theorem growth_zero (a : ℕ → ℝ) (m : ℕ) : growth a m 0 = 1 := by
  simp [growth]

theorem growth_init (a : ℕ → ℝ) (r : ℕ) : growth a 0 (r+1) = 0 := by
  simp [growth]

theorem growth_succ (a : ℕ → ℝ) (m r : ℕ) :
    growth a (m+1) (r+1) = growth a m (r+1) + a r * growth a m r := by
  simp only [growth,Nat.choose_succ_succ,Nat.cast_add,Finset.prod_range_succ]
  ring

theorem growth_nonneg {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (m r : ℕ) : 0 ≤ growth a m r :=
  mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => ha i))

theorem growth_step {a S T : ℕ → ℝ} {m : ℕ} {w : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ r, S r ≤ growth a m r * w)
    (hz : T 0 ≤ S 0) (ht : ∀ r, T (r+1) ≤ S (r+1) + a r * S r) (r : ℕ) :
    T r ≤ growth a (m+1) r * w := by
  cases r with
  | zero => simpa only [growth_zero] using hz.trans (hs 0)
  | succ r =>
    refine (ht r).trans ?_
    rw [growth_succ,add_mul,mul_assoc]
    exact add_le_add (hs _) (mul_le_mul_of_nonneg_left (hs _) (ha r))

def symFactors (k : ℕ) (v : ℝ) (r : ℕ) : ℝ := symRate k r * v

theorem symFactors_nonneg {v : ℝ} (hv : 0 ≤ v) (k r : ℕ) : 0 ≤ symFactors k v r :=
  mul_nonneg (symRate_nonneg _ _) hv

theorem symFactors_prod {v : ℝ} (hv : 0 ≤ v) (k r : ℕ) :
    ∏ i ∈ range r, symFactors k v i ≤
      ((1 + r * (k : ℝ)⁻¹) * v)^r / r.factorial := by
  have h (i : ℕ) (hi : i ∈ range r) :
      symFactors k v i ≤ ((1 + r * (k : ℝ)⁻¹) * v) / (i+1 : ℝ) := by
    rw [symFactors,symRate,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.mem_range.mp hi).le) (by positivity))) hv) (by positivity)
  refine (Finset.prod_le_prod₀ (fun _ _ => symFactors_nonneg hv _ _) h).trans ?_
  have hf : ∏ i ∈ range r, (i+1 : ℝ) = (r.factorial : ℝ) := by
    clear h
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm]
  rw [Finset.prod_div_distrib,hf,Finset.prod_const,Finset.card_range]

theorem factorial_recip (r : ℕ) (hr : 0 < r) :
    (r.factorial : ℝ)⁻¹ ≤ (Real.exp 1 / r)^r := by
  have he := Real.pow_div_factorial_le_exp r (Nat.cast_nonneg (α := ℝ) r) r
  rw [show Real.exp (r : ℝ) = (Real.exp 1)^r by
    rw [← Real.exp_nat_mul,mul_one]] at he
  rw [div_pow,le_div_iff₀ (by positivity : 0 < (r : ℝ)^r),mul_comm,← div_eq_mul_inv]
  exact he

theorem growth_sym {v : ℝ} (hv : 0 ≤ v) (k m r : ℕ) (hr : 0 < r) :
    growth (symFactors k v) m r ≤
      (Real.exp 1 ^ 2 * m * v * (1 + r * (k : ℝ)⁻¹) / (r : ℝ)^2)^r := by
  have he := mul_le_mul (Nat.choose_le_pow_div (α := ℝ) r m)
    (symFactors_prod hv k r) (Finset.prod_nonneg (fun _ _ => symFactors_nonneg hv _ _))
    (by positivity)
  refine he.trans ?_
  rw [div_eq_mul_inv,div_eq_mul_inv]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (factorial_recip r hr) (by positivity))
    (mul_le_mul_of_nonneg_left (factorial_recip r hr) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← mul_pow,← mul_pow,← mul_pow]
  exact le_of_eq (by congr 1; ring)


end QuantumSwitch.Accuracy.Optimal.Moderate
