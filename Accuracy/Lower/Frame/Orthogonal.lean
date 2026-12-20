import Accuracy.Lower.Frame.Gram

/-!
# Subspaces for changes at a specified last time

A vector may be an arbitrary finite superposition of histories, with
an external spectator. In each summand of a last-change subspace the
named suffix is unchanged and the last modified oracle has zero mixed
Gram matrix with the base oracle. Such a subspace is orthogonal to the
entire space of earlier changes.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped ComplexConjugate

section Euclidean

variable {A I : Type} [Fintype A]

@[simp] theorem overlap_zero_left (v : A → ℂ) : overlap 0 v = 0 := by simp [overlap]
@[simp] theorem overlap_zero_right (v : A → ℂ) : overlap v 0 = 0 := by simp [overlap]

theorem overlap_add_left (u v w : A → ℂ) :
    overlap (u + v) w = overlap u w + overlap v w := by
  simp [overlap, add_mul, Finset.sum_add_distrib]

theorem overlap_add_right (u v w : A → ℂ) :
    overlap u (v + w) = overlap u v + overlap u w := by
  simp [overlap, mul_add, Finset.sum_add_distrib]

theorem overlap_flip (u v : A → ℂ) : overlap v u = conj (overlap u v) := by
  simp [overlap, mul_comm]

theorem overlap_sum_left (s : Finset I) (u : I → A → ℂ) (v : A → ℂ) :
    overlap (∑ i ∈ s, u i) v = ∑ i ∈ s, overlap (u i) v := by
  simp only [overlap, Finset.sum_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem overlap_sum_right (s : Finset I) (u : A → ℂ) (v : I → A → ℂ) :
    overlap u (∑ i ∈ s, v i) = ∑ i ∈ s, overlap u (v i) := by
  simp only [overlap, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem weight_sum (s : Finset I) (u : I → A → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → overlap (u i) (u j) = 0) :
    weight (∑ i ∈ s, u i) = ∑ i ∈ s, weight (u i) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← overlap_self, overlap_sum_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [overlap_sum_right, Finset.sum_eq_single_of_mem i hi, overlap_self]
  exact fun j hj hji => h i hi j hj (Ne.symm hji)

theorem weight_add_orthogonal {u v : A → ℂ} (h : overlap u v = 0) :
    weight (u + v) = weight u + weight v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← overlap_self, overlap_add_left, overlap_add_right,
    overlap_add_right, overlap_flip u v, h]
  simp [overlap_self]

end Euclidean

variable {T X Y : Register} {n : ℕ} {E R : Type} [Fintype E] [Fintype R] [DecidableEq R]

abbrev Space (c : Comb T X Y n) (E R : Type) := R × (Fin n → E) × c.env × Y

def atom (c : Comb T X Y n) (A : Family T E n) (r : R) (x : X) :
    Space c E R → ℂ :=
  fun z => if r = z.1 then lines c A z.2.1 z.2.2.1 z.2.2.2 x else 0

theorem atom_pair (c : Comb T X Y n) (A B : Family T E n) (r s : R) (x y : X) :
    overlap (atom c A r x) (atom c B s y) =
      if r = s then gram c A B x y else 0 := by
  by_cases hr : r = s
  · subst s
    simp [overlap, Fintype.sum_prod_type, atom, gram, Matrix.sum_apply, Matrix.mul_apply]
  · simp [overlap, Fintype.sum_prod_type, atom, hr]

/-- Span over arbitrary inputs and spectator values for each allowed filling. -/
def sector (c : Comb T X Y n) (R : Type) [DecidableEq R] (p : Family T E n → Prop) :
    Submodule ℂ (Space c E R → ℂ) :=
  Submodule.span ℂ {z | ∃ A, p A ∧ ∃ r x, z = atom c A r x}

variable {c : Comb T X Y n} {p q : Family T E n → Prop} {u v : Space c E R → ℂ}

omit [Fintype E] [Fintype R] in
theorem atom_mem {A : Family T E n} (h : p A) (r : R) (x : X) :
    atom c A r x ∈ sector c R p :=
  Submodule.subset_span ⟨A,h,r,x,rfl⟩

omit [Fintype E] [Fintype R] in
theorem sector_mono (hp : ∀ A, p A → q A) : sector c R p ≤ sector c R q := by
  apply Submodule.span_mono
  rintro z ⟨A,hA,r,x,rfl⟩
  exact ⟨A,hp A hA,r,x,rfl⟩

theorem sector_orthogonal (hp : u ∈ sector c R p) (hq : v ∈ sector c R q)
    (h : ∀ A, p A → ∀ B, q B → gram c A B = 0) : overlap u v = 0 := by
  induction hp using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨A,hA,r,x,rfl⟩
    induction hq using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨B,hB,s,y,rfl⟩
      simp [atom_pair, h A hA B hB]
    | zero => simp
    | add _ _ _ _ hi hj => rw [overlap_add_right, hi, hj, add_zero]
    | smul z _ _ hi => rw [overlap_smul_right, hi, mul_zero]
  | zero => simp
  | add _ _ _ _ hi hj => rw [overlap_add_left, hi, hj, add_zero]
  | smul z _ _ hi => rw [overlap_smul_left, hi, mul_zero]

/-- A fixed isometric filling. -/
structure Base (T : Register) (E : Type) [Fintype E] (n : ℕ) where
  family : Family T E n
  iso : ∀ j, innerStep (family j) (family j) = 1

namespace Base

def before (b : Base T E n) (m : ℕ) (A : Family T E n) : Prop :=
  ∀ j, m ≤ j.val → A j = b.family j

def last (b : Base T E n) (s : Fin n) (A : Family T E n) : Prop :=
  b.before (s.val+1) A ∧ innerStep (b.family s) (A s) = 0

variable {b : Base T E n} {s t : Fin n}

theorem before_last (hu : u ∈ sector c R (b.before t.val))
    (hv : v ∈ sector c R (b.last t)) : overlap u v = 0 := by
  apply sector_orthogonal hu hv
  intro A hA B hB
  refine gram_zero c A B t ?_ ?_
  · rw [hA t le_rfl, hB.2]
  · intro j hj
    rw [hA j (le_of_lt hj), hB.1 j hj, b.iso]

theorem last_last (hu : u ∈ sector c R (b.last s))
    (hv : v ∈ sector c R (b.last t)) (hne : s ≠ t) : overlap u v = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact before_last (sector_mono (fun A hA j hj => hA.1 j (le_trans h hj)) hu) hv
  · rw [overlap_flip v u, before_last
      (sector_mono (fun A hA j hj => hA.1 j (le_trans h hj)) hv) hu, map_zero]

theorem sum_last (s : Finset (Fin n)) (w : Fin n → Space c E R → ℂ)
    (h : ∀ i ∈ s, w i ∈ sector c R (b.last i)) :
    weight (∑ i ∈ s, w i) = ∑ i ∈ s, weight (w i) :=
  weight_sum s w fun i hi j hj hne => last_last (h i hi) (h j hj) hne

end Base
end QuantumSwitch.Accuracy.Lower.Frame
