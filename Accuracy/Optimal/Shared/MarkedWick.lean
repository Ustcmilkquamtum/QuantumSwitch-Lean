import QuantumSwitch.Gaussian.Wishart
import Mathlib.GroupTheory.Perm.Fin

/-!
# Wick's formula with a distinguished pair

Separating the image of the added position gives the constant term and
one column replacement at each earlier position. This derives the first
moment without differentiating under an integral sign.
-/

open Equiv Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

variable {n : ℕ} {I : Type}

def wordMonomial (u v : Fin n → I) (x : I → ℂ) : ℂ :=
  ∏ t, conj (x (u t)) * x (v t)

theorem wordMonomial_cons (u v : Fin n → I) (a b : I) (x : I → ℂ) :
    wordMonomial (Fin.cons a u) (Fin.cons b v) x =
      conj (x a) * x b * wordMonomial u v x := by
  rw [wordMonomial,Fin.prod_univ_succ]
  simp [wordMonomial]

variable [DecidableEq I]

theorem marked_weight_zero (u v : Fin n → I) (a b : I) (σ : Perm (Fin n)) :
    matchWeight (Fin.cons a u) (Fin.cons b v) (Perm.decomposeFin.symm (0,σ)) =
      delta a b * matchWeight u v σ := by
  rw [matchWeight,Fin.prod_univ_succ]
  simp [matchWeight,Perm.decomposeFin_symm_apply_succ]

theorem marked_weight_succ (u v : Fin n → I) (a b : I) (σ : Perm (Fin n)) (s : Fin n) :
    matchWeight (Fin.cons a u) (Fin.cons b v) (Perm.decomposeFin.symm (s.succ,σ)) =
      delta a (v s) * matchWeight u (Function.update v s b) σ := by
  rw [matchWeight,Fin.prod_univ_succ,Perm.decomposeFin_symm_apply_zero,
    Fin.cons_zero,Fin.cons_succ,matchWeight]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Fin.cons_succ,Perm.decomposeFin_symm_apply_succ]
  by_cases he : σ t = s
  · simp [he]
  · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using he),
      Fin.cons_succ,Function.update_of_ne he]

variable [Fintype I]

def meanWord (u v : Fin n → I) : ℂ := ∫ x, wordMonomial u v x ∂standard I

theorem meanWord_wick (u v : Fin n → I) : meanWord u v = ∑ σ, matchWeight u v σ :=
  wick_term u v

theorem marked_wick (u v : Fin n → I) (a b : I) :
    meanWord (Fin.cons a u) (Fin.cons b v) =
      delta a b * meanWord u v +
        ∑ s, delta a (v s) * meanWord u (Function.update v s b) := by
  simp_rw [meanWord_wick]
  rw [← Equiv.sum_comp Perm.decomposeFin.symm,Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp_rw [marked_weight_zero,marked_weight_succ,Finset.mul_sum]

end QuantumSwitch.Accuracy.Optimal.Shared
