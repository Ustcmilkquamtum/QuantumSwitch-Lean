import Accuracy.Lower.Bernstein
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The mixed response of a named-slot multilinear tester

The physical tests use only two real diameters per variable. The ideal
linear term is compared against the sum of all marked occurrences. This
also proves the estimate for finite adaptive mixtures of orders.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower

open Function Complex
variable {S V : Type} [DecidableEq S] [AddCommGroup V] [Module ℂ V]

def Along (s : Finset S) (f : (S → V) → ℂ) : Prop :=
  ∀ i ∈ s, ∀ (R : S → V) (x y : V) (t : ℂ),
    f (update R i (x + t • y)) = f (update R i x) + t * f (update R i y)

def perturb (s : Finset S) (R : S → V) (D : V) (t : ℂ) (i : S) : V :=
  if i ∈ s then R i + t • D else R i

def marked (s : Finset S) (f : (S → V) → ℂ) (D : V) (R : S → V) :=
  ∑ i ∈ s, f (update R i D)

@[simp] theorem perturb_zero (s : Finset S) (R : S → V) (D : V) :
    perturb s R D 0 = R := by
  funext i
  simp [perturb]

private theorem perturb_update {s : Finset S} {i : S} (hi : i ∉ s)
    (R : S → V) (x D : V) (t : ℂ) :
    perturb s (update R i x) D t = update (perturb s R D t) i x := by
  funext j
  by_cases hj : j = i
  · subst j; simp [perturb, hi]
  · simp [perturb, hj]

namespace Along

variable {s r : Finset S} {f : (S → V) → ℂ} (hf : Along s f)
include hf

theorem diameter (R : S → V) (D : V) :
    Diameter s.card (fun t => f (perturb s R D t)) (marked s f D R) := by
  induction s using Finset.induction_on generalizing R with
  | empty =>
    have h (t : ℂ) : perturb ∅ R D t = R := by funext i; simp [perturb]
    simpa [h, marked] using (Diameter.const 0 (f R))
  | @insert i s hi ih =>
    have hs : Along s f := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hp (t : ℂ) : perturb (insert i s) R D t =
        update (perturb s R D t) i (R i + t • D) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [perturb]
      · simp [perturb, hj]
    have eq (t : ℂ) : f (perturb (insert i s) R D t) =
        f (perturb s R D t) + t * f (perturb s (update R i D) D t) := by
      rw [hp, hf i (Finset.mem_insert_self _ _), perturb_update hi,
        ← perturb_update hi R (R i), update_eq_self]
    have e := (ih hs R).next (ih hs (update R i D))
    simpa only [Finset.card_insert_of_notMem hi, eq, marked, Finset.sum_insert hi,
      perturb_zero, add_comm] using e

theorem add_smul (R : S → V) (D E : V) (z : ℂ) :
    marked s f (D + z • E) R = marked s f D R + z * marked s f E R := by
  simp only [marked, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i hi => hf i hi R D E z)

theorem smul (R : S → V) (D : V) (z : ℂ) :
    marked s f (z • D) R = z * marked s f D R := by
  have he := hf.add_smul R 0 0 1
  simp only [one_smul, add_zero, one_mul, left_eq_add] at he
  simpa [he] using hf.add_smul R 0 D z

theorem other (hr : Disjoint r s) (D : V) : Along s (marked r f D) := by
  intro j hj R x y t
  simp only [marked, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hne : j ≠ i := fun e => Finset.disjoint_left.mp hr hi (e ▸ hj)
  rw [update_comm hne, update_comm (f := R) hne x, update_comm (f := R) hne y]
  exact hf j hj (update R i D) x y t

theorem bound (hs : 0 < s.card) (R : S → V) (D : V) (u v : ℂ) {ε : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 1 → ‖f (perturb s R D t) - (u + t * v)‖ ≤ ε) :
    ‖marked s f D R - v‖ ≤ (Real.exp 1 ^ 2 + 1) * s.card * ε :=
  ((hf.diameter R D).sub (Diameter.linear hs u v)).bernstein hs h

/-- A Wirtinger response isolated from the real and imaginary diameters. -/
theorem response (hs : 0 < s.card) (R : S → V) (D E : V) (u v : ℂ) {ε : ℝ}
    (h₁ : ∀ t : ℝ, |t| ≤ 1 →
      ‖f (perturb s R (D + E) t) - (u + t * v)‖ ≤ ε)
    (h₂ : ∀ t : ℝ, |t| ≤ 1 →
      ‖f (perturb s R (I • (D - E)) t) - (u + t * (I * v))‖ ≤ ε) :
    ‖marked s f D R - v‖ ≤ (Real.exp 1 ^ 2 + 1) * s.card * ε := by
  have a := hf.bound hs R _ _ _ h₁
  have b := hf.bound hs R _ _ _ h₂
  have hp : marked s f (D + E) R = marked s f D R + marked s f E R := by
    simpa using hf.add_smul R D E 1
  have hn : marked s f (D - E) R = marked s f D R - marked s f E R := by
    simpa [sub_eq_add_neg] using hf.add_smul R D E (-1)
  rw [hp] at a
  rw [hf.smul, hn, ← mul_sub, norm_mul, Complex.norm_I, one_mul] at b
  have ht := (norm_add_le _ _).trans (add_le_add a b)
  rw [show marked s f D R + marked s f E R - v +
      (marked s f D R - marked s f E R - v) = 2 * (marked s f D R - v) by ring,
    norm_mul] at ht
  norm_num at ht ⊢
  linarith

end Along

def phase (b : Bool) : ℂ := if b then I else 1

def direction (D E : V) (b : Bool) := if b then I • (D - E) else D + E

theorem Along.complex_response {s : Finset S} {f : (S → V) → ℂ} (hf : Along s f)
    (hs : 0 < s.card) (R : S → V) (D E : V) (v : ℂ) {ε : ℝ}
    (h : ∀ b (t : ℝ), |t| ≤ 1 →
      ‖f (perturb s R (direction D E b) t) - (t : ℂ) * (phase b * v)‖ ≤ ε) :
    ‖marked s f D R - v‖ ≤ (Real.exp 1 ^ 2 + 1) * s.card * ε := by
  apply hf.response hs R D E 0 v
  · simpa [phase, direction] using h false
  · simpa [phase, direction] using h true

/-- The mixed response searched for in (qubit-mixed), with a uniform
numerical factor from the two Cauchy estimates. -/
theorem mixed_response {A B : Finset S} {f : (S → V) → ℂ} (hA : Along A f)
    (hB : Along B f) (hd : Disjoint A B) (ha : 0 < A.card) (hb : 0 < B.card)
    (R : S → V) (D E : V) {ε : ℝ}
    (h : ∀ a b (t s : ℝ), |t| ≤ 1 → |s| ≤ 1 →
      ‖f (perturb A (perturb B R (direction D E b) s) (direction D E a) t) -
        ((t : ℂ) * phase a) * ((s : ℂ) * phase b)‖ ≤ ε) :
    ‖marked B (marked A f D) D R - 1‖ ≤
      (Real.exp 1 ^ 2 + 1) * B.card * ((Real.exp 1 ^ 2 + 1) * A.card * ε) := by
  apply (hB.other hd D).complex_response hb R D E 1
  intro b s hs
  rw [mul_one]
  apply hA.complex_response ha _ D E
  intro a t ht
  simpa only [mul_assoc] using h a b t s ht hs

end QuantumSwitch.Accuracy.Lower
