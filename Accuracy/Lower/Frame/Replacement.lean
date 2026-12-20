import Accuracy.Lower.Frame.LocalBound

/-!
# A single replacement on a linear combination of histories

The two amplitudes in this relation have identical coefficients and
identical histories, except for the specified occurrence. Operations
on earlier records preserve the relation. This allows a differentiated
occurrence to be the last change even after arbitrary earlier tests.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function

variable {T X Y : Register} {n : ℕ} {E R S : Type} [Fintype E] [Fintype R] [Fintype S]
  [DecidableEq R] [DecidableEq S] {C : Comb T X Y n} {b : Base T E n}
  {s t : Fin n} {u v : Space C E R → ℂ} {F : E → CMatrix T}

theorem pair_sum {I A B : Type} [AddCommMonoid A] [AddCommMonoid B] (s : Finset I)
    (f : I → A) (g : I → B) :
    (∑ i ∈ s, f i, ∑ i ∈ s, g i) = ∑ i ∈ s, (f i,g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

def replacement (C : Comb T X Y n) (R : Type) [DecidableEq R] (b : Base T E n)
    (s : Fin n) (F : E → CMatrix T) :
    Submodule ℂ ((Space C E R → ℂ) × (Space C E R → ℂ)) :=
  fromInputs b s (fun A r x => (atom C (update A s F) r x, atom C A r x))

omit [Fintype R] in
theorem replacement_atom {A : Family T E n} (hA : b.before s.val A)
    (r : R) (x : X) (F : E → CMatrix T) :
    (atom C (update A s F) r x,atom C A r x) ∈ replacement C R b s F :=
  Submodule.subset_span ⟨A,hA,r,x,rfl⟩

omit [Fintype R] in
theorem replacement_last (h : (u,v) ∈ replacement C R b s F)
    (hz : innerStep (b.family s) F = 0) : u ∈ sector C R (b.last s) := by
  change (u,v).1 ∈ _
  generalize (u,v) = z at *
  induction h using Submodule.span_induction with
  | mem z hz' =>
    rcases hz' with ⟨A,hA,r,x,rfl⟩
    apply atom_mem
    constructor
    · intro j hj
      rw [update_of_ne (show j ≠ s from ne_of_gt hj), hA j (Nat.le_of_succ_le hj)]
    · rw [update_self, hz]
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => exact Submodule.add_mem _ hi hj
  | smul z _ _ hi => exact Submodule.smul_mem _ z hi

theorem replacement_touch (h : (u,v) ∈ replacement C R b s F) (ht : t < s)
    (M : Matrix (S × E) (R × E) ℂ) :
    (touch C t M u,touch C t M v) ∈ replacement C S b s F := by
  change (touch C t M (u,v).1,touch C t M (u,v).2) ∈ _
  generalize (u,v) = z at *
  induction h using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨A,hA,r,x,rfl⟩
    simp only [touch_atom, update_of_ne (ne_of_lt ht)]
    rw [pair_sum]
    apply Submodule.sum_mem
    intro a _
    rw [Function.update_comm (ne_of_gt ht)]
    apply replacement_atom
    intro j hj
    rw [update_of_ne (ne_of_gt (lt_of_lt_of_le ht hj)), hA j hj]
  | zero => simp; exact Submodule.zero_mem _
  | add _ _ _ _ hi hj =>
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    exact Submodule.add_mem _ hi hj
  | smul z _ _ hi =>
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
    exact Submodule.smul_mem _ z hi

omit [Fintype R] [Fintype E] in
theorem atom_zero_at (C : Comb T X Y n) (A : Family T E n) (s : Fin n) (r : R) (x : X) :
    atom C (update A s 0) r x = 0 := by
  funext z
  have he : (fun j => update A s 0 j (z.2.1 j)) = update (fun j => A j (z.2.1 j)) s 0 := by
    funext j
    by_cases h : j = s <;> simp [h]
  have hz : C.amp (update (fun j => A j (z.2.1 j)) s 0) z.2.2.1 = 0 :=
    map_zero (slotMap C (fun j => A j (z.2.1 j)) s z.2.2.1)
  simp [atom, lines, he, hz]

omit [Fintype R] [DecidableEq R] [Fintype E] in
theorem insert_diagonal (C : Comb T X Y n) (A : Family T E n) (s : Fin n)
    (g : R → S) (F : R → E → CMatrix T) (r : R) (x : X) :
    insertAt C s (fun a j => if g j = a then F j else 0) A r x =
      atom C (update A s (F r)) (g r) x := by
  rw [insertAt, Finset.sum_eq_single (g r)]
  · simp
  · intro a _ ha
    rw [ite_eq_right (Ne.symm ha), atom_zero_at]
  · simp

end QuantumSwitch.Accuracy.Lower.Frame
