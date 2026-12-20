import Accuracy.Lower.Frame.Marked
import Accuracy.Lower.Frame.Euclidean

/-!
# Slicing off a spectator and one private coordinate

Each private record can be isolated after the circuit. The rest of
the history, the final inaccessible register, and the visible output
are spectators to this elementary linear operator.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function
open scoped ComplexConjugate

variable {T X Y : Register} {n : ℕ} {E R S U : Type}
  [Fintype E] [Fintype R] [Fintype S] [Fintype U]
  {c : Comb T X Y n} {s : Fin n}

abbrev ExceptAt (s : Fin n) (E : Type) := {i : Fin n // i ≠ s} → E
abbrev Outside (c : Comb T X Y n) (s : Fin n) (E : Type) := ExceptAt s E × c.env × Y

def fill (s : Fin n) (e : E) (h : ExceptAt s E) : Fin n → E :=
  (Equiv.funSplitAt s E).symm (e,h)

omit [Fintype E] in
@[simp] theorem fill_self (s : Fin n) (e : E) (h : ExceptAt s E) :
    fill s e h s = e := congrArg Prod.fst ((Equiv.funSplitAt s E).apply_symm_apply (e,h))

omit [Fintype E] in
theorem update_fill (s : Fin n) (e f : E) (h : ExceptAt s E) :
    update (fill s e h) s f = fill s f h := by
  have he (x : E) (i : {i : Fin n // i ≠ s}) : fill s x h i.val = h i :=
    congrFun (congrArg Prod.snd ((Equiv.funSplitAt s E).apply_symm_apply (x,h))) i
  funext i
  by_cases hi : i = s
  · subst i; simp
  · exact (Function.update_of_ne hi _ _).trans
      ((he e ⟨i,hi⟩).trans (he f ⟨i,hi⟩).symm)

def splitAt (c : Comb T X Y n) (s : Fin n) (E R : Type) :
    Outside c s E × (R × E) ≃ Space c E R where
  toFun z := (z.2.1,fill s z.2.2 z.1.1,z.1.2)
  invFun z := ((((Equiv.funSplitAt s E) z.2.1).2,z.2.2),z.1,((Equiv.funSplitAt s E) z.2.1).1)
  left_inv z := by simp [fill]
  right_inv z := by
    change (z.1, (Equiv.funSplitAt s E).symm ((Equiv.funSplitAt s E) z.2.1), z.2.2) = z
    rw [Equiv.symm_apply_apply]

def atRecord (s : Fin n) (v : Space c E R → ℂ) (o : Outside c s E) (r : R × E) :=
  v (splitAt c s E R (o,r))

omit [Fintype S] in
theorem touch_apply (s : Fin n) (M : Matrix (S × E) (R × E) ℂ) (v : Space c E R → ℂ)
    (a : S) (h : Fin n → E) (y : c.env × Y) :
    touch c s M v (a,h,y) = ∑ i : R × E, M (a,h s) i * v (i.1,update h s i.2,y) := rfl

omit [Fintype S] in
theorem touch_record (s : Fin n) (M : Matrix (S × E) (R × E) ℂ) (v : Space c E R → ℂ)
    (o : Outside c s E) :
    atRecord s (touch c s M v) o = M *ᵥ atRecord s v o := by
  funext r
  simp [atRecord, splitAt, touch_apply, update_fill, Matrix.mulVec, dotProduct]

theorem split_weight (s : Fin n) (v : Space c E R → ℂ) :
    weight v = ∑ o, weight (atRecord s v o) := by
  unfold weight
  rw [← (splitAt c s E R).sum_comp (fun x => ‖v x‖ ^ 2), Fintype.sum_prod_type]
  rfl

theorem split_overlap (s : Fin n) (u v : Space c E R → ℂ) :
    overlap u v = ∑ o, overlap (atRecord s u o) (atRecord s v o) := by
  unfold overlap
  rw [← (splitAt c s E R).sum_comp (fun x => conj (u x) * v x), Fintype.sum_prod_type]
  rfl

theorem touch_adjoint (s : Fin n) (M : Matrix (S × E) (R × E) ℂ)
    (u : Space c E S → ℂ) (v : Space c E R → ℂ) :
    overlap u (touch c s M v) = overlap (touch c s Mᴴ u) v := by
  rw [split_overlap s, split_overlap s (touch _ _ _ _)]
  apply Finset.sum_congr rfl
  intro o _
  rw [touch_record, touch_record, adjoint_pair]

theorem touch_bound {a : ℝ} {M : Matrix (S × E) (R × E) ℂ} (h : Bound a M)
    (s : Fin n) (v : Space c E R → ℂ) :
    weight (touch c s M v) ≤ a * weight v := by
  rw [split_weight s, split_weight s v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  rw [touch_record]
  exact h _

omit [Fintype U] in
theorem touch_comp (s : Fin n) (M : Matrix (S × E) (R × E) ℂ)
    (N : Matrix (U × E) (S × E) ℂ) (v : Space c E R → ℂ) :
    touch c s N (touch c s M v) = touch c s (N * M) v := by
  funext z
  obtain ⟨⟨o,r⟩,rfl⟩ := (splitAt c s E U).surjective z
  exact congrFun (show atRecord s (touch c s N (touch c s M v)) o =
      atRecord s (touch c s (N * M) v) o by
    rw [touch_record, touch_record, touch_record, Matrix.mulVec_mulVec]) r

end QuantumSwitch.Accuracy.Lower.Frame
