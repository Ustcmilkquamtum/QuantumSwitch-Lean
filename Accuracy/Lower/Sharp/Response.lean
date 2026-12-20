import Accuracy.Lower.Sharp.Bernstein
import Accuracy.Lower.Response

/-!
# Mixed responses with the exact product of the slot counts

The two real axes recover each complex mark with no extra loss. The
quadrature certificate also carries the derivative at the origin.
-/

open Function Complex
noncomputable section
namespace QuantumSwitch.Accuracy.Lower

variable {S V : Type} [DecidableEq S] [AddCommGroup V] [Module ℂ V]
  {s : Finset S} {f : (S → V) → ℂ}

theorem Along.sharp_certificate (hf : Along s f) (R : S → V) (D : V) :
    Sharp.Certificate s.card (fun t => f (perturb s R D t)) (marked s f D R) := by
  induction s using Finset.induction_on generalizing R with
  | empty =>
    have h (t : ℂ) : perturb ∅ R D t = R := by funext i; simp [perturb]
    simpa [h, marked] using (Sharp.Certificate.const 0 (f R))
  | @insert i s hi ih =>
    have hs : Along s f := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have ep (t : ℂ) : perturb (insert i s) R D t =
        update (perturb s R D t) i (R i + t • D) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [perturb]
      · simp [perturb, hj]
    have eu (x : V) (t : ℂ) : perturb s (update R i x) D t =
        update (perturb s R D t) i x := by
      funext j
      by_cases hj : j = i
      · subst j; simp [perturb, hi]
      · simp [perturb, hj]
    have eq (t : ℂ) : f (perturb (insert i s) R D t) =
        f (perturb s R D t) + t * f (perturb s (update R i D) D t) := by
      rw [ep, hf i (Finset.mem_insert_self _ _), eu, ← eu (R i), update_eq_self]
    have e := (ih hs R).next (ih hs (update R i D))
    simpa only [Finset.card_insert_of_notMem hi, eq, marked, Finset.sum_insert hi,
      perturb_zero, add_comm] using e

theorem Along.sharp_bound (hf : Along s f) (hs : 0 < s.card) (R : S → V) (D : V) (u v : ℂ) {ε : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 1 → ‖f (perturb s R D t) - (u + t * v)‖ ≤ ε) :
    ‖marked s f D R - v‖ ≤ (s.card:ℝ) * ε :=
  ((hf.sharp_certificate R D).sub (Sharp.Certificate.linear hs u v)).bernstein hs h

/-- A Wirtinger response isolated from the real and imaginary diameters. -/
theorem Along.sharp_response (hf : Along s f) (hs : 0 < s.card) (R : S → V) (D E : V) (u v : ℂ) {ε : ℝ}
    (h₁ : ∀ t : ℝ, |t| ≤ 1 →
      ‖f (perturb s R (D + E) t) - (u + t * v)‖ ≤ ε)
    (h₂ : ∀ t : ℝ, |t| ≤ 1 →
      ‖f (perturb s R (I • (D - E)) t) - (u + t * (I * v))‖ ≤ ε) :
    ‖marked s f D R - v‖ ≤ (s.card:ℝ) * ε := by
  have a := hf.sharp_bound hs R _ _ _ h₁
  have b := hf.sharp_bound hs R _ _ _ h₂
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

theorem Along.sharp_complex_response {s : Finset S} {f : (S → V) → ℂ} (hf : Along s f)
    (hs : 0 < s.card) (R : S → V) (D E : V) (v : ℂ) {ε : ℝ}
    (h : ∀ b (t : ℝ), |t| ≤ 1 →
      ‖f (perturb s R (direction D E b) t) - (t : ℂ) * (phase b * v)‖ ≤ ε) :
    ‖marked s f D R - v‖ ≤ (s.card:ℝ) * ε := by
  apply hf.sharp_response hs R D E 0 v
  · simpa [phase, direction] using h false
  · simpa [phase, direction] using h true

/-- The mixed response searched for in (qubit-mixed), with the exact
product of the two degrees. -/
theorem sharp_mixed_response {A B : Finset S} {f : (S → V) → ℂ} (hA : Along A f)
    (hB : Along B f) (hd : Disjoint A B) (ha : 0 < A.card) (hb : 0 < B.card)
    (R : S → V) (D E : V) {ε : ℝ}
    (h : ∀ a b (t s : ℝ), |t| ≤ 1 → |s| ≤ 1 →
      ‖f (perturb A (perturb B R (direction D E b) s) (direction D E a) t) -
        ((t : ℂ) * phase a) * ((s : ℂ) * phase b)‖ ≤ ε) :
    ‖marked B (marked A f D) D R - 1‖ ≤
      (B.card:ℝ) * ((A.card:ℝ) * ε) := by
  apply (hB.other hd D).sharp_complex_response hb R D E 1
  intro b s hs
  rw [mul_one]
  apply hA.sharp_complex_response ha _ D E
  intro a t ht
  simpa only [mul_assoc] using h a b t s ht hs

end QuantumSwitch.Accuracy.Lower
