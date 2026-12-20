import QuantumSwitch.Haar.Monomials

/-!
# The column Casimir is the transposition sum on words

The variables commute. Counting transpositions before quotienting by
this relation retains the multiplicity of each repeated letter.
-/

open Finset MvPolynomial Equiv
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} {n : ℕ}

theorem mon_restrict (a : Fin (n+1) → E) (b : Fin (n+1) → K) (r s : Fin n) :
    mon a (b ∘ swap r.castSucc s.castSucc) =
    X (a (Fin.last n), b (Fin.last n)) * mon (Young.trim a) (Young.trim b ∘ swap r s) := by
  rw [← Young.fixLast_swap,mon_step]
  have he : Young.trim (b ∘ Young.fixLast n (swap r s)) = Young.trim b ∘ swap r s := by
    ext i
    simp only [Young.trim,Function.comp_apply,Young.fixLast_cast]
  rw [he, Function.comp_apply, Young.fixLast_top]

theorem mon_swap_last (a : Fin (n+1) → E) (b : Fin (n+1) → K) (r : Fin n) :
    mon a (b ∘ swap (Fin.last n) r.castSucc) =
    X (a (Fin.last n), Young.trim b r) *
      mon (Young.trim a) (Function.update (Young.trim b) r (b (Fin.last n))) := by
  have he : Young.trim (b ∘ swap (Fin.last n) r.castSucc) =
      Function.update (Young.trim b) r (b (Fin.last n)) := by
    ext s
    by_cases h : s = r
    · subst s; simp [Young.trim]
    simp only [Young.trim,Function.comp_apply,Function.update_of_ne h,
      swap_apply_of_ne_of_ne s.castSucc_lt_last.ne
        ((Fin.castSucc_injective _).ne h)]
  rw [mon_step,he, Function.comp_apply, swap_apply_left]

theorem sum_Iio_last {A : Type} [AddCommMonoid A] (f : Fin (n+1) → A) :
    ∑ i ∈ Iio (Fin.last n), f i = ∑ r : Fin n, f r.castSucc := by
  have he : Iio (Fin.last n) = univ.image (@Fin.castSucc n) := by
    ext i
    induction i using Fin.lastCases with
    | last =>
      simp only [mem_Iio,lt_self_iff_false,mem_image,mem_univ,true_and]
      exact iff_of_false id (by rintro ⟨j,hj⟩; exact j.castSucc_lt_last.ne hj)
    | cast i => simp
  rw [he, sum_image (Fin.castSucc_injective _).injOn]

variable [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]

theorem casimir_mon (a : Fin n → E) (b : Fin n → K) :
    casimir n (mon a b) = ∑ r, ∑ s ∈ Iio r, mon a (b ∘ swap r s) := by
  induction n with
  | zero =>
    rw [mon_empty]
    simp [casimir_apply,square_apply,R_apply]
  | succ n ih =>
    rw [mon_step,casimir_mul_X,ih,Fin.sum_univ_castSucc]
    congr 1
    · rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum, ← Fin.finsetImage_castSucc_Iio,sum_image (Fin.castSucc_injective _).injOn]
      exact sum_congr rfl fun s _ => (mon_restrict a b r s).symm
    rw [sum_Iio_last]
    simp_rw [R_mon,Finset.mul_sum]
    rw [sum_comm]
    simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,mon_swap_last]

end QuantumSwitch.Haar
