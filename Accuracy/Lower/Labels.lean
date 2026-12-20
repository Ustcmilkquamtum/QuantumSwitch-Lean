import Accuracy.Lower.Plan

/-!
# Partition of the mixed response by physical order

The order is evaluated recursively inside every instrument outcome.
Summing the two possibilities recovers the independently named pair
sum, including both off-diagonal orientations of a private mark.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower

open QIT Matrix Function QuantumSwitch.Circuit

variable {S : Type}

def names (A : S → Bool) (Ω : Finset S) := Ω.filter (fun i => A i)

def other (A : S → Bool) : S → Bool := fun i => !A i

@[simp] theorem other_other (A : S → Bool) : other (other A) = A := by
  funext i; simp [other]

@[simp] theorem mem_names {A : S → Bool} {Ω : Finset S} {i : S} :
    i ∈ names A Ω ↔ i ∈ Ω ∧ A i = true := Finset.mem_filter

theorem names_sub (A : S → Bool) (Ω : Finset S) : names A Ω ⊆ Ω :=
  Finset.filter_subset _ _

variable [DecidableEq S]

omit [DecidableEq S] in
theorem names_disjoint (A : S → Bool) (Ω : Finset S) :
    Disjoint (names A Ω) (names (other A) Ω) := by
  apply Finset.disjoint_left.mpr
  intro s ha hb
  simp [other, (mem_names.mp ha).2] at hb

theorem names_insert {i : S} (A : S → Bool) (Ω : Finset S) (h : A i = true) :
    names A (insert i Ω) = insert i (names A Ω) := by
  ext j
  by_cases hj : j = i
  · subst j; simp [h]
  · simp [hj]

theorem names_skip {i : S} (A : S → Bool) (Ω : Finset S) (h : A i = false) :
    names A (insert i Ω) = names A Ω := by
  ext j
  by_cases hj : j = i
  · subst j; simp [h]
  · simp [hj]

variable {X Y : Register} {Ω : Finset S} {c : Tree X Y Ω}

def markAt (W : Families S) (e : Bool) (i : S) : Families S :=
  update W i (mark e (W i))

omit [DecidableEq S] in
theorem joinK_sum {K L X Y Z : Type} [Fintype Y] [DecidableEq Y]
    (D : Finset S) (U : S → K → Matrix Z Y ℂ) (V : L → Matrix Y X ℂ) :
    joinK (∑ i ∈ D, U i) V = ∑ i ∈ D, joinK (U i) V := by
  funext k
  simp only [joinK, Finset.sum_apply, Matrix.sum_mul]

omit [DecidableEq S] in
theorem cross_sum_left {K X Y : Type} [Fintype K] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (D : Finset S) (U : S → K → Matrix Y X ℂ)
    (V : K → Matrix Y X ℂ) :
    cross (∑ i ∈ D, U i) V = ∑ i ∈ D, cross (U i) V := by
  apply LinearMap.ext
  intro ρ
  simp only [cross_apply, LinearMap.sum_apply, Finset.sum_apply, Matrix.sum_mul]
  rw [Finset.sum_comm]

namespace Plan

theorem base_congr (t : Plan c) {W V : Families S} (h : ∀ i ∈ Ω, W i = V i) :
    t.base W = t.base V := by
  induction t with
  | finish D U hu => rfl
  | query s hs R child ih =>
    rw [base, base, ih (fun i hi => h i (Finset.mem_insert_of_mem hi)),
      h s (Finset.mem_insert_self _ _)]
  | branch M U hu child ih =>
    funext ⟨i,k⟩
    simp only [base, ih i h]

theorem once_sum (t : Plan c) (A : S → Bool) (e : Bool) (W : Families S) :
    t.once A e W = ∑ i ∈ names A Ω, t.base (markAt W e i) := by
  induction t with
  | finish D U hu => simp [once, names]
  | @query Y Ω s hs R next child ih =>
    have hout : s ∉ names A Ω := fun h => hs (names_sub _ _ h)
    have hskip : child.base (markAt W e s) = child.base W := by
      apply child.base_congr
      intro i hi
      exact update_of_ne (show i ≠ s from fun h => hs (h ▸ hi)) _ _
    have hsum : joinK (child.once A e W) (memory R (W s)) =
        ∑ i ∈ names A Ω, joinK (child.base (markAt W e i)) (memory R ((markAt W e i) s)) := by
      rw [ih, joinK_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : s ≠ i := fun h => hout (h.symm ▸ hi)
      rw [markAt, update_of_ne hne]
    cases h : A s
    · rw [once, names_skip A Ω h]
      simp only [base, h, Bool.false_eq_true, ite_false]
      exact hsum
    · rw [once, names_insert A Ω h, Finset.sum_insert hout]
      simp only [base, h, ite_true, hskip]
      rw [hsum, add_comm]
      simp [markAt]
  | branch M U hu child ih =>
    funext ⟨i,k⟩
    simp only [once, base, ih, joinK_sum, Finset.sum_apply]

theorem once_congr (t : Plan c) (A : S → Bool) (e : Bool)
    {W V : Families S} (h : ∀ i ∈ Ω, W i = V i) :
    t.once A e W = t.once A e V := by
  rw [once_sum, once_sum]
  refine Finset.sum_congr rfl fun i hi => t.base_congr ?_
  intro j hj
  by_cases he : j = i
  · subst j; simp [markAt, h i hj]
  · simp [markAt, he, h j hj]

theorem twice_sum (t : Plan c) (A : S → Bool) (e : Bool) (W : Families S) :
    t.twice A e W + t.twice (other A) e W =
      ∑ i ∈ names A Ω, t.once (other A) e (markAt W e i) := by
  induction t with
  | finish D U hu => simp [twice, names]
  | @query Y Ω s hs R next child ih =>
    have hout : s ∉ names A Ω := fun h => hs (names_sub _ _ h)
    have hskip : child.once (other A) e (markAt W e s) = child.once (other A) e W := by
      apply child.once_congr
      intro i hi
      exact update_of_ne (show i ≠ s from fun h => hs (h ▸ hi)) _ _
    have hadd :
        joinK (child.twice A e W) (memory R (W s)) +
        joinK (child.twice (other A) e W) (memory R (W s)) =
        ∑ i ∈ names A Ω, joinK (child.once (other A) e (markAt W e i))
          (memory R ((markAt W e i) s)) := by
      have hm : joinK (child.twice A e W + child.twice (other A) e W) (memory R (W s)) =
          joinK (child.twice A e W) (memory R (W s)) +
            joinK (child.twice (other A) e W) (memory R (W s)) := by
        funext k; simp [joinK, Matrix.add_mul]
      rw [← hm, ih, joinK_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : s ≠ i := fun h => hout (h.symm ▸ hi)
      simp only [markAt, update_of_ne hne]
    cases h : A s
    · have hk : other A s = true := by simp [other, h]
      rw [twice, twice, names_skip A Ω h]
      simp only [h, hk, Bool.false_eq_true, ite_false, ite_true, once]
      rw [← add_assoc, hadd, Finset.sum_add_distrib]
      congr 1
      change joinK (child.once (other (other A)) e W) _ = _
      rw [other_other, once_sum, joinK_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : s ≠ i := fun he => hout (he.symm ▸ hi)
      simp only [markAt, update_of_ne hne]
    · have hk : other A s = false := by simp [other, h]
      rw [twice, twice, names_insert A Ω h, Finset.sum_insert hout]
      simp only [h, hk, Bool.false_eq_true, ite_false, ite_true, once, hskip]
      rw [add_right_comm, hadd, add_comm]
      simp [markAt]
      rfl
  | branch M U hu child ih =>
    funext ⟨i,k⟩
    simp only [twice, once, Pi.add_apply, joinK, ← Matrix.add_mul, Finset.sum_apply,
      ← Matrix.sum_mul]
    simpa only [Pi.add_apply, Finset.sum_apply] using
      congrArg (fun T => T k.1 * U i k.2) (ih i)

end Plan
end QuantumSwitch.Accuracy.Lower
