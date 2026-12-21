import Accuracy.Optimal.Precision.PoolBudget

/-!
# Products of independently indexed memories

The sizes of the supported spaces depend on the history and on the
cell. Factoring out a single site leaves its whole complement intact.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped MatrixOrder ComplexOrder Kronecker

namespace Joint

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Register}

abbrev All (X : I → Register) := (i : I) → X i
abbrev Rest (X : I → Register) (i : I) := (j : { j // j ≠ i }) → X j

def form (V : (i : I) → CMatrix (X i)) : CMatrix (All X) :=
  Matrix.of fun x y => ∏ i, V i (x i) (y i)

def other (V : (i : I) → CMatrix (X i)) (i : I) : CMatrix (Rest X i) :=
  form (X := fun j : { j // j ≠ i } => X j) (fun j => V j)

omit [DecidableEq I] in
theorem form_entry (V : (i : I) → CMatrix (X i)) (x y : All X) :
    form V x y = ∏ i, V i (x i) (y i) := rfl

theorem factor (V : (i : I) → CMatrix (X i)) (i : I) :
    form V = Iso.perm (V i ⊗ₖ other V i) (Equiv.piSplitAt i _) (Equiv.piSplitAt i _) := by
  ext x y
  rw [form_entry,Fintype.prod_eq_mul_prod_compl i]
  rw [Finset.prod_subtype _ (fun j => show j ∈ ({i}ᶜ : Finset I) ↔ j ≠ i by simp)]
  rfl

omit [DecidableEq I] in
theorem form_one (X : I → Register) :
    form (fun i => (1 : CMatrix (X i))) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [form,Matrix.one_apply]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply,ite_eq_right h,form_entry]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Matrix.one_apply,ite_eq_right hi])

omit [DecidableEq I] in
theorem form_smul (c : I → ℝ) (V : (i : I) → CMatrix (X i)) :
    form (fun i => c i • V i) = (∏ i, c i) • form V := by
  ext x y
  simp [form,Complex.real_smul,Finset.prod_mul_distrib]

theorem other_entry (V : (i : I) → CMatrix (X i)) (i : I)
    (x y : Rest X i) : other V i x y = ∏ j : {j // j ≠ i}, V j (x j) (y j) := rfl

theorem compare {I : Type} [Fintype I] [DecidableEq I] {X : I → Register}
    {A B : (i : I) → CMatrix (X i)} (ha : ∀ i, 0 ≤ A i) (h : ∀ i, A i ≤ B i) :
    0 ≤ form A ∧ form A ≤ form B := by
  cases isEmpty_or_nonempty I with
  | inl hi =>
    have H (V : (i : I) → CMatrix (X i)) : form V = 1 := by
      have he : V = (fun i => (1 : CMatrix (X i))) := funext fun x => isEmptyElim x
      rw [he,form_one]
    rw [H A,H B]
    exact ⟨zero_le_one,le_rfl⟩
  | inr hi =>
    let i := Classical.choice hi
    have ht : 0 ≤ other A i ∧ other A i ≤ other B i :=
      compare (I := {j // j ≠ i}) (X := fun j => X j.val)
        (A := fun j => A j.val) (B := fun j => B j.val)
        (fun j => ha j.val) (fun j => h j.val)
    rw [factor A i,factor B i]
    constructor
    · have hu : 0 ≤ A i ⊗ₖ other A i :=
        ((ha i).posSemidef.kronecker ht.1.posSemidef).nonneg
      exact Iso.perm_mono _ hu
    · exact Iso.perm_mono _ ((Iso.right_mono (h i) ht.1).trans
        (Iso.left_mono ((ha i).trans (h i)) ht.2))
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (by simp)

theorem lower {V : (i : I) → CMatrix (X i)} (h : ∀ i, 1 ≤ V i) : 1 ≤ form V := by
  simpa only [form_one] using (compare (A := fun i => (1 : CMatrix (X i)))
    (fun _ => zero_le_one) h).2

theorem upper {V : (i : I) → CMatrix (X i)} (ha : ∀ i, 0 ≤ V i)
    (c : I → ℝ) (h : ∀ i, V i ≤ c i • (1 : CMatrix (X i))) :
    form V ≤ (∏ i, c i) • (1 : CMatrix (All X)) := by
  have hp := (compare ha h).2
  rw [form_smul,form_one] at hp
  exact hp

end Joint

end QuantumSwitch.Accuracy.Optimal.Precision
