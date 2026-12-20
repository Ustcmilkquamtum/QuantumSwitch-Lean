import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Counting Wick pairings by matching the fibers of two index words -/

open Equiv Finset
noncomputable section
namespace QuantumSwitch.Gaussian

variable {I A : Type}

abbrev Fiber (a : A → I) (i : I) := {t : A // a t = i}

abbrev Matching (a b : A → I) := {e : Perm A // ∀ t, a t = b (e t)}

def linkFibers {a b : A → I} (e : Matching a b) (i : I) : Fiber a i ≃ Fiber b i where
  toFun t := ⟨e.val t, (e.property t).symm.trans t.property⟩
  invFun t := ⟨e.val.symm t, by rw [e.property,Equiv.apply_symm_apply,t.property]⟩
  left_inv t := Subtype.ext (e.val.symm_apply_apply _)
  right_inv t := Subtype.ext (e.val.apply_symm_apply _)

def linkAll {a b : A → I} (σ : ∀ i, Fiber a i ≃ Fiber b i) : Matching a b :=
  ⟨((sigmaFiberEquiv a).symm.trans (Equiv.sigmaCongrRight σ)).trans (sigmaFiberEquiv b),
    fun t => (σ (a t) ⟨t,rfl⟩).property.symm⟩

theorem linkAll_apply {a b : A → I} (σ : ∀ i, Fiber a i ≃ Fiber b i) (i : I) (x : Fiber a i) :
    (linkAll σ).val x = (σ i x).val := by
  rcases x with ⟨x,rfl⟩
  rfl

def matchingEquiv (a b : A → I) : Matching a b ≃ (∀ i, Fiber a i ≃ Fiber b i) where
  toFun := linkFibers
  invFun := linkAll
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro t
    rfl
  right_inv σ := by
    funext i
    apply Equiv.ext
    intro t
    exact Subtype.ext (linkAll_apply σ i t)

variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def repeats (a : A → I) (i : I) : ℕ := Fintype.card (Fiber a i)

omit [Fintype I] in
theorem fiber_count (a b : A → I) (i : I) :
    Fintype.card (Fiber a i ≃ Fiber b i) =
      if repeats a i = repeats b i then (repeats a i).factorial else 0 := by
  unfold repeats
  split
  · rename_i h; exact Fintype.card_equiv (Fintype.equivOfCardEq h)
  rename_i h
  exact Fintype.card_eq_zero_iff.mpr ⟨fun e => h (Fintype.card_congr e)⟩

theorem matching_count (a b : A → I) :
    Fintype.card (Matching a b) =
      ∏ i, if repeats a i = repeats b i then (repeats a i).factorial else 0 := by
  rw [Fintype.card_congr (matchingEquiv a b),Fintype.card_pi]
  exact prod_congr rfl fun i _ => fiber_count a b i

end QuantumSwitch.Gaussian
