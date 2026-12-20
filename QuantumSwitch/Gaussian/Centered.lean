import QuantumSwitch.Gaussian.Omitted
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Centering a product of two Gaussian contractions

Independent words may share entries arbitrarily across factors.
Both permutations must fix each deleted position. Summing over the
deletions cancels precisely the pairs with a common fixed point.
-/

open MeasureTheory Equiv Finset
noncomputable section
namespace QuantumSwitch.Gaussian

variable {A I J : Type} [Fintype A] [DecidableEq A]

def survives (σ τ : Perm A) : Prop := ∀ t, σ t ≠ t ∨ τ t ≠ t

open Classical in
theorem cancel_common (σ τ : Perm A) :
    ∑ S ∈ (univ : Finset A).powerset, (-1 : ℂ)^S.card * (fixing S σ * fixing S τ) =
      if survives σ τ then 1 else 0 := by
  let v (t : A) := delta (σ t) t * delta (τ t) t
  have he := prod_sub (fun _ : A => (1 : ℂ)) v univ
  simp only [prod_const_one,mul_one,v,prod_mul_distrib] at he
  rw [show (∑ S ∈ (univ : Finset A).powerset, (-1 : ℂ)^S.card * (fixing S σ * fixing S τ)) =
    ∏ t, (1 - v t) from he.symm]
  split
  · rename_i h
    refine prod_eq_one fun t _ => ?_
    rcases h t with h | h <;> simp [v,delta,h]
  rename_i h
  unfold survives at h
  push Not at h
  obtain ⟨t,hσ,hτ⟩ := h
  exact prod_eq_zero (mem_univ t) (by simp [v,delta,hσ,hτ])

open Classical in
theorem center_sum (f g : Perm A → ℂ) :
    ∑ S ∈ (univ : Finset A).powerset, (-1 : ℂ)^S.card *
      ((∑ σ, f σ * fixing S σ) * ∑ τ, g τ * fixing S τ) =
      ∑ σ, ∑ τ, if survives σ τ then f σ * g τ else 0 := by
  simp only [sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  calc
    _ = f σ * g τ * ∑ S ∈ (univ : Finset A).powerset,
          (-1 : ℂ)^S.card * (fixing S σ * fixing S τ) := by
      rw [mul_sum]
      exact sum_congr rfl fun S _ => by ring
    _ = _ := by rw [cancel_common]; split <;> simp

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def paired (a b : A → I) (c d : A → J) (z : (I → ℂ) × (J → ℂ)) (t : A) :=
  bilinearEntry a b z.1 t * bilinearEntry c d z.2 t

def diagonal (a b : A → I) (c d : A → J) (t : A) := delta (a t) (b t) * delta (c t) (d t)

abbrev joint (I J : Type) [Fintype I] [Fintype J] := (standard I).prod (standard J)

omit [DecidableEq I] [DecidableEq J] [Fintype A] [DecidableEq A] in
theorem paired_integrable (a b : A → I) (c d : A → J) (S : Finset A) :
    Integrable (fun z => ∏ t ∈ S, paired a b c d z t) (joint I J) := by
  simp only [paired,prod_mul_distrib]
  exact (subset_integrable S a b).mul_prod (subset_integrable S c d)

open Classical in
theorem centered_wick (a b : A → I) (c d : A → J) :
    (∫ z, ∏ t, (paired a b c d z t - diagonal a b c d t) ∂joint I J) =
      ∑ σ, ∑ τ, if survives σ τ then matchWeight a b σ * matchWeight c d τ else 0 := by
  simp_rw [prod_sub (paired a b c d _) (diagonal a b c d) univ]
  rw [integral_finsetSum _ (fun S _ =>
    ((paired_integrable a b c d (univ \ S)).const_mul ((-1 : ℂ)^S.card)).mul_const
      (∏ t ∈ S, diagonal a b c d t)), ← center_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [integral_mul_const,integral_const_mul,← wick_omitted,← wick_omitted]
  simp only [paired,diagonal,prod_mul_distrib]
  rw [joint,integral_prod_mul
    (fun x => ∏ t ∈ univ \ S, bilinearEntry a b x t)
    (fun y => ∏ t ∈ univ \ S, bilinearEntry c d y t)]
  ring

end QuantumSwitch.Gaussian
