import Accuracy.Allocation.Factorial.Series

/-! # Subset expansion of a map linear in each named query slot -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Factorial

open Finset Function

variable {J V W : Type} [DecidableEq J] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {F : (J → V) → W}

def Separate (F : (J → V) → W) :=
  ∀ (a : J → V) (i : J) (x y : V) (z : ℂ),
    F (update a i (x + z • y)) = F (update a i x) + z • F (update a i y)

theorem Separate.scale (h : Separate F) (a : J → V) (i : J) (x : V) (z : ℂ) :
    F (update a i (z • x)) = z • F (update a i x) := by
  have h₀ : F (update a i 0) = 0 := by
    apply add_left_cancel (a := F (update a i 0))
    simpa only [one_smul,add_zero] using (h a i 0 0 1).symm
  simpa only [zero_add,h₀] using h a i 0 x z

def chooseSlots (S : Finset J) (a b : J → V) (i : J) := if i ∈ S then b i else a i

omit [AddCommGroup V] [Module ℂ V] in
theorem choose_insert (S : Finset J) (a b : J → V) (i : J) :
    chooseSlots (insert i S) a b = update (chooseSlots S a b) i (b i) := by
  ext j
  by_cases he : j = i
  · subst j; simp [chooseSlots]
  simp [chooseSlots,he]

theorem Separate.scale_subset (h : Separate F) (a : J → V) (z : ℂ) (S : Finset J) :
    F (chooseSlots S a (z • a)) = z^S.card • F a := by
  induction S using Finset.induction_on with
  | empty => simp [show chooseSlots ∅ a (z • a) = a by ext; simp [chooseSlots]]
  | @insert i S hi ih =>
    have he : update (chooseSlots S a (z • a)) i (a i) = chooseSlots S a (z • a) := by
      rw [show a i = chooseSlots S a (z • a) i by simp [chooseSlots,hi],update_eq_self]
    rw [choose_insert,Pi.smul_apply,h.scale,he,ih,card_insert_of_notMem hi,pow_succ',mul_smul]

theorem Separate.expand (h : Separate F) (a b : J → V) (z : ℂ) (D : Finset J) :
    F (chooseSlots D a (a + z • b)) =
      ∑ S ∈ D.powerset, z^S.card • F (chooseSlots S a b) := by
  induction D using Finset.induction_on generalizing a with
  | empty =>
    have he (g : J → V) : chooseSlots ∅ a g = a := by ext; simp [chooseSlots]
    simp [he]
  | @insert i D hi ih =>
    let a' := update a i (b i)
    have h₀ : update (chooseSlots D a (a + z • b)) i (a i) =
        chooseSlots D a (a + z • b) := by
      rw [show a i = chooseSlots D a (a + z • b) i by simp [chooseSlots,hi],update_eq_self]
    have h₁ : update (chooseSlots D a (a + z • b)) i (b i) =
        chooseSlots D a' (a' + z • b) := by
      ext j
      by_cases he : j = i
      · subst j; simp [chooseSlots,a',hi]
      simp [chooseSlots,a',he]
    have h₂ (S : Finset J) : chooseSlots (insert i S) a b = chooseSlots S a' b := by
      ext j
      by_cases he : j = i
      · subst j; simp [chooseSlots,a']
      simp [chooseSlots,a',he]
    rw [choose_insert,Pi.add_apply,Pi.smul_apply,h _ _ _ _ _,h₀,h₁,ih,ih,
      sum_powerset_insert hi,Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    have his : i ∉ S := fun hi' => hi (mem_powerset.mp hS hi')
    rw [h₂,card_insert_of_notMem his,pow_succ',mul_smul]

theorem Separate.expand_all [Fintype J] (h : Separate F) (a b : J → V) (z : ℂ) :
    F (a + z • b) = ∑ S ∈ (univ : Finset J).powerset, z^S.card • F (chooseSlots S a b) := by
  have he : chooseSlots univ a (a + z • b) = a + z • b := by ext; simp [chooseSlots]
  simpa only [he] using h.expand a b z univ

end QuantumSwitch.Accuracy.Allocation.Factorial
