import Accuracy.Allocation.Markov
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# From the marked-subset expansion to factorial moments

The coefficients of the generating function at 1 count sets of
erasures. This counts subsets even when their labels occur at different
physical times on different classical histories.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Factorial

open Polynomial Finset

variable {J : Type} [Fintype J] {M : ℕ} {m : J → ℕ} {f : J → ℝ}
  {g : Finset (Fin M) → ℝ} {p b n : ℝ}

theorem coefficient (h : ∀ t : ℝ, 0 ≤ t →
    ∑ j, (1+t)^(m j) * f j = ∑ S ∈ (univ : Finset (Fin M)).powerset, t^S.card * g S) (l : ℕ) :
    ∑ j, ((m j).choose l:ℝ) * f j = ∑ S ∈ (univ : Finset (Fin M)).powersetCard l, g S := by
  let P : ℝ[X] := ∑ j, (1+X)^(m j) * C (f j)
  let Q : ℝ[X] := ∑ S ∈ (univ : Finset (Fin M)).powerset, X^S.card * C (g S)
  have he : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ici_infinite (0:ℝ)).mono ?_)
    intro t ht
    change eval t P = eval t Q
    simpa only [P,Q,Polynomial.eval_finsetSum,eval_mul,eval_add,eval_one,eval_X,eval_C,
      eval_pow] using h t ht
  have hh := congrArg (fun A : ℝ[X] => A.coeff l) he
  rw [Finset.powersetCard_eq_filter,Finset.sum_filter]
  simpa only [P,Q,Polynomial.finsetSum_coeff,coeff_mul_C,coeff_one_add_X_pow,coeff_X_pow,
    ite_mul,one_mul,zero_mul,eq_comm] using hh

theorem factorial_bound
    (h : ∀ t : ℝ, 0 ≤ t →
      ∑ j, (1+t)^(m j) * f j = ∑ S ∈ (univ : Finset (Fin M)).powerset, t^S.card * g S)
    (hg : ∀ S, g S ≤ b * p^S.card) (l : ℕ) :
    ∑ j, ((m j).choose l:ℝ) * f j ≤ (M.choose l:ℝ) * (b*p^l) := by
  rw [coefficient h l]
  refine (sum_le_sum (g := fun _ => b*p^l) (fun S hS => (hg S).trans_eq ?_)).trans_eq ?_
  · rw [(mem_powersetCard.mp hS).2]
  rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem square_split (a : ℕ) (f : ℝ) (hn : 0 < n) :
    n^2 * ((1+(a:ℝ)/n)^2 * f) =
      n^2*f + (2*n+1)*((a:ℝ)*f) + 2*((a.choose 2:ℝ)*f) := by
  rw [Nat.cast_choose_two]
  field_simp
  ring

theorem square_bound (hb : 0 ≤ b) (hp : 0 ≤ p) (hn : 1 ≤ n) (hm : M*p ≤ n)
    (h : ∀ l, ∑ j, ((m j).choose l:ℝ) * f j ≤ (M.choose l:ℝ) * (b*p^l)) :
    ∑ j, (1+(m j:ℝ)/n)^2 * f j ≤ 5*b := by
  have hn' : 0 < n := by linarith
  have h₀ : ∑ j, f j ≤ b := by simpa using h 0
  have h₁ : ∑ j, (m j:ℝ) * f j ≤ n*b := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hb)
    simpa [mul_assoc,mul_comm,mul_left_comm] using h 1
  have h₂ : 2 * ∑ j, ((m j).choose 2:ℝ) * f j ≤ n^2*b := by
    refine (mul_le_mul_of_nonneg_left (h 2) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ (M:ℝ)*p) hm 2) hb)
    rw [Nat.cast_choose_two]
    nlinarith only [show 0 ≤ M*b*p^2 by positivity]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn')
  simp_rw [Finset.mul_sum,square_split _ _ hn',Finset.sum_add_distrib]
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  have h₃ := mul_le_mul_of_nonneg_left h₀ (sq_nonneg n)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*n+1)
  nlinarith only [h₂,h₃,h₄,mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ n*b by positivity)]

end QuantumSwitch.Accuracy.Allocation.Factorial
