import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterating a squared-norm inequality with a commutator error

The final form is linear in the initial and terminal masses, so it
can be summed over arbitrary measurements. It also works when an
intermediate mass is zero.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Finset

def Defect (d a b c : ℝ) : Prop := b^2 ≤ a*(c+d*b)

theorem Defect.sum {I : Type} {s : Finset I} {d : ℝ} {a b c : I → ℝ}
    (hd : 0 ≤ d) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i ∈ s, Defect d (a i) (b i) (c i)) :
    Defect d (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  have he i : 0 ≤ c i + d*b i := add_nonneg (hc i) (mul_nonneg hd (hb i))
  have hf i (hi : i ∈ s) :
      b i ≤ Real.sqrt (a i)*Real.sqrt (c i+d*b i) := by
    rw [← Real.sqrt_mul (ha i)]
    exact (Real.sqrt_sq (hb i)).symm.le.trans (Real.sqrt_le_sqrt (h i hi))
  have hw := pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => hb i)) (Finset.sum_le_sum hf) 2
  apply hw.trans
  have hs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i))
    (fun i => Real.sqrt (c i+d*b i))
  simpa only [Real.sq_sqrt (ha _),Real.sq_sqrt (he _),sum_add_distrib,Finset.mul_sum] using hs

theorem defect_next {d a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : Defect d a b c) (hr : (r+d)*a < b) : r*b < c := by
  have h' := mul_lt_mul_of_pos_right hr hb
  have : a * (r*b) < a*c := by
    unfold Defect at h
    linarith only [h,h']
  exact lt_of_mul_lt_mul_left this ha

theorem moment_from_growth {d r : ℝ} {m : ℕ} {a : ℕ → ℝ}
    (hd : 0 ≤ d) (hr : 0 < r) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i < m, Defect d (a i) (a (i+1)) (a (i+2)))
    (h₀ : (r + m*d)*a 0 < a 1) :
    ∀ i ≤ m, (r + ((m-i : ℕ):ℝ)*d)*a i < a (i+1) ∧
      r^i*a 1 ≤ a (i+1) := by
  intro i hi
  induction i with
  | zero => simpa using h₀
  | succ i ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have hf : 0 < a (i+1) :=
      lt_of_le_of_lt (mul_nonneg (by positivity) (ha _)) h₁
    have hdiff : ((m-i:ℕ):ℝ) = ((m-(i+1):ℕ):ℝ) + 1 := by
      exact_mod_cast (show m-i = m-(i+1)+1 by omega)
    have hh : (r+((m-(i+1):ℕ):ℝ)*d)*a (i+1) < a (i+2) := by
      apply defect_next (ha i) hf (h i (by omega))
      rw [hdiff] at h₁
      convert h₁ using 2
      ring
    refine ⟨hh,?_⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul (le_add_of_nonneg_right (by positivity))
      h₂ (mul_nonneg (by positivity) (ha 1)) (by positivity)).trans hh.le

theorem moment_linear {d r : ℝ} {m : ℕ} {a : ℕ → ℝ}
    (hd : 0 ≤ d) (hr : 0 < r) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i < m, Defect d (a i) (a (i+1)) (a (i+2))) :
    a 1 ≤ (r + m*d)*a 0 + a (m+1)/r^m := by
  by_cases h₀ : a 1 ≤ (r + m*d)*a 0
  · exact h₀.trans (le_add_of_nonneg_right (div_nonneg (ha _) (by positivity)))
  have hi := (moment_from_growth hd hr ha h (lt_of_not_ge h₀) m le_rfl).2
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (ha 0))
  exact (le_div_iff₀ (by positivity : 0 < r^m)).mpr (by rw [mul_comm]; exact hi)

end QuantumSwitch.Accuracy.Optimal.Moments
