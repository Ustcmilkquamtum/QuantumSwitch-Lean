import QuantumSwitch.Gaussian.Wick
import Mathlib.Algebra.Group.End

/-!
# Wick contractions with prescribed fixed points

Omitting positions gives a permutation of the other factors. Extending
that permutation fixes every omitted position, even for the empty product.
-/

open MeasureTheory Finset Equiv
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Gaussian

def delta {I : Type} [DecidableEq I] (i j : I) : ℂ := if i = j then 1 else 0

variable {A I : Type} [Fintype A] [DecidableEq A] [DecidableEq I]

def matchWeight (a b : A → I) (σ : Perm A) : ℂ := ∏ t, delta (a t) (b (σ t))

def fixing (S : Finset A) (σ : Perm A) : ℂ := ∏ t ∈ S, delta (σ t) t

theorem sum_fixing (S : Finset A) (f : Perm A → ℂ) :
    (∑ σ, f σ * fixing S σ) =
      ∑ σ : Perm {t // t ∉ S}, f (Perm.ofSubtype σ) := by
  let P : Perm A → Prop := fun σ => ∀ t, ¬ (t ∉ S) → σ t = t
  have hz (σ : Perm A) (h : ¬ P σ) : f σ * fixing S σ = 0 := by
    unfold P at h
    push Not at h
    obtain ⟨t,ht,he⟩ := h
    rw [fixing,prod_eq_zero (f := fun x => delta (σ x) x) ht (show delta (σ t) t = 0 from ite_eq_right he),mul_zero]
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  rw [sum_eq_zero (s := univ (α := Subtype (fun x => ¬ P x))) (fun i _ => hz i.val i.property),
      add_zero]
  symm
  refine Fintype.sum_equiv (Perm.subtypeEquivSubtypePerm (fun t => t ∉ S)) _ _ fun σ => ?_
  change f (Perm.ofSubtype σ) = f (Perm.ofSubtype σ) * fixing S (Perm.ofSubtype σ)
  rw [fixing,prod_eq_one (fun t ht => show delta ((Perm.ofSubtype σ) t) t = 1 from
    ite_eq_left (Perm.ofSubtype_apply_of_not_mem σ (not_not.mpr ht))),mul_one]

theorem extend_weight (S : Finset A) (a b : A → I) (σ : Perm {t // t ∉ S}) :
    matchWeight a b (Perm.ofSubtype σ) =
      (∏ t : {t // t ∉ S}, delta (a t) (b (σ t))) * ∏ t ∈ S, delta (a t) (b t) := by
  rw [matchWeight,← prod_sdiff (subset_univ S)]
  congr 1
  · rw [prod_subtype (p := fun t => t ∉ S) _ (by simp)]
    exact prod_congr rfl fun t _ => by rw [Perm.ofSubtype_apply_coe]
  refine prod_congr rfl fun t ht => ?_
  rw [Perm.ofSubtype_apply_of_not_mem σ (not_not.mpr ht)]

def bilinearEntry (a b : A → I) (x : I → ℂ) (t : A) : ℂ := conj (x (a t)) * x (b t)

variable [Fintype I]

omit [Fintype A] [DecidableEq A] [DecidableEq I] in
theorem subset_integrable (S : Finset A) (a b : A → I) :
    Integrable (fun x => ∏ t ∈ S, bilinearEntry a b x t) (standard I) := by
  have he (x : I → ℂ) :
      ∏ t ∈ S, bilinearEntry a b x t =
      (∏ t : S, conj (x (a t))) * ∏ t : S, x (b t) := by
    rw [← prod_coe_sort]
    exact prod_mul_distrib
  simp_rw [he]
  exact word_integrable (fun t : S => a t) (fun t : S => b t)

theorem wick_omitted (S : Finset A) (a b : A → I) :
    (∫ x, ∏ t ∈ univ \ S, bilinearEntry a b x t ∂standard I) *
      (∏ t ∈ S, delta (a t) (b t)) =
      ∑ σ, matchWeight a b σ * fixing S σ := by
  have he (x : I → ℂ) :
      ∏ t ∈ univ \ S, bilinearEntry a b x t =
      ∏ t : {t // t ∉ S}, conj (x (a t)) * x (b t) :=
    prod_subtype _ (by simp) _
  simp_rw [he]
  rw [wick_delta (fun t : {t // t ∉ S} => a t) (fun t => b t),sum_mul,sum_fixing]
  exact sum_congr rfl fun σ _ => (extend_weight S a b σ).symm

end QuantumSwitch.Gaussian
