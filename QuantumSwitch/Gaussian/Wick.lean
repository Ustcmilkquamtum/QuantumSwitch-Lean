import QuantumSwitch.Gaussian.Moments
import QuantumSwitch.Gaussian.Matchings
import Mathlib.Tactic.Linarith

/-! # Wick's rule for any finite collection of circular complex Gaussians -/

open MeasureTheory Finset Equiv
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Gaussian

theorem mixed_integrable (n m : ℕ) :
    Integrable (fun z => conj z ^ n * z ^ m) standardOne := by
  refine ((integrable_const (1 : ℝ)).add (norm_moment_integrable (n+m))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
  simp only [norm_mul,norm_pow,Complex.norm_conj,← pow_add,Pi.add_apply]
  rw [Nat.mul_comm 2,pow_mul]
  nlinarith [sq_nonneg (‖z‖^(n+m) - 1)]

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I]

theorem prod_repeats (a : A → I) (v : I → ℂ) :
    (∏ t, v (a t)) = ∏ i, v i ^ repeats a i := by
  rw [← Fintype.prod_fiberwise' a v]
  simp only [prod_const,card_univ,repeats]

theorem split_product (a : A → I) (b : B → I) (x : I → ℂ) :
    (∏ t, conj (x (a t))) * (∏ t, x (b t)) =
      ∏ i, conj (x i) ^ repeats a i * x i ^ repeats b i := by
  rw [prod_repeats a (fun i => conj (x i)),prod_repeats b x,prod_mul_distrib]

omit [DecidableEq I] in
theorem word_integrable (a : A → I) (b : B → I) :
    Integrable (fun x => (∏ t, conj (x (a t))) * (∏ t, x (b t))) (standard I) := by
  classical
  simp_rw [split_product]
  exact Integrable.fintype_prod (μ := fun _ => standardOne)
    (f := fun i z => conj z ^ repeats a i * z ^ repeats b i)
    (fun i => mixed_integrable _ _)

variable [DecidableEq A]

theorem wick_count (a b : A → I) :
    (∫ x, ∏ t, conj (x (a t)) * x (b t) ∂standard I) = (Fintype.card (Matching a b) : ℂ) := by
  simp_rw [prod_mul_distrib,split_product]
  rw [factor_integral (fun i z => conj z ^ repeats a i * z ^ repeats b i), matching_count,
    Nat.cast_prod]
  exact prod_congr rfl fun i _ => by rw [monomial_moment]; split <;> simp

theorem wick (a b : A → I) :
    (∫ x, ∏ t, conj (x (a t)) * x (b t) ∂standard I) =
      ∑ σ : Perm A, if ∀ t, a t = b (σ t) then (1 : ℂ) else 0 := by
  rw [wick_count,Fintype.card_subtype (fun σ : Perm A => ∀ t, a t = b (σ t))]
  simp

theorem wick_delta (a b : A → I) :
    (∫ x, ∏ t, conj (x (a t)) * x (b t) ∂standard I) =
      ∑ σ : Perm A, ∏ t, if a t = b (σ t) then (1 : ℂ) else 0 := by
  rw [wick]
  apply sum_congr rfl
  intro σ _
  split
  · rename_i h; simp [h]
  rename_i h
  obtain ⟨t,ht⟩ := not_forall.mp h
  exact (prod_eq_zero (mem_univ t) (ite_eq_right ht)).symm

end QuantumSwitch.Gaussian
