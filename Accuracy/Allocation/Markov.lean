import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Accuracy.Lower.Response

/-!
# Endpoint Markov inequality for marked slots

The scalar tests in A.S3.2 are complex. For each scalar multiplier we
interpolate the *real part* after x ↦ (1−x)/2. Chebyshev extremality at 1
gives the sharp factor 2N². The additional N comes from the unperturbed
circuit. The multilinearity hypothesis concerns named slots and permits
a classically chosen order.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation

open Polynomial Function Complex
open scoped ComplexConjugate
open Lower

def Endpoint (n : ℕ) (f : ℂ → ℂ) (d : ℂ) : Prop :=
  ∀ c : ℂ, ∃ p : ℝ[X], p.natDegree ≤ n ∧
    (∀ x : ℝ, p.eval x = (c * f (((1 - x) / 2 : ℝ) : ℂ)).re) ∧
    (derivative p).eval 1 = -(c * d).re / 2

namespace Endpoint

variable {n : ℕ} {f g : ℂ → ℂ} {d e : ℂ}

theorem const (n : ℕ) (a : ℂ) : Endpoint n (fun _ => a) 0 := by
  intro c
  exact ⟨C (c*a).re, by rw [natDegree_C]; omega, by simp, by simp⟩

theorem sub (hf : Endpoint n f d) (hg : Endpoint n g e) :
    Endpoint n (fun t => f t - g t) (d - e) := by
  intro c
  obtain ⟨p, hp, he, hd⟩ := hf c
  obtain ⟨q, hq, he', hd'⟩ := hg c
  refine ⟨p - q, natDegree_sub_le _ _ |>.trans (max_le hp hq), ?_, ?_⟩
  · simp only [eval_sub, he, he', mul_sub, Complex.sub_re, implies_true]
  · rw [map_sub, eval_sub, hd, hd', mul_sub, Complex.sub_re]
    ring

theorem next (hf : Endpoint n f d) (hg : Endpoint n g e) :
    Endpoint (n + 1) (fun t => f t + t * g t) (d + g 0) := by
  intro c
  obtain ⟨p, hp, he, hd⟩ := hf c
  obtain ⟨q, hq, he', _⟩ := hg c
  refine ⟨p + (1 - X) * C (1/2) * q, ?_, ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
    have h₁ : ((1 : ℝ[X]) - X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    have h₂ := natDegree_mul_le (p := (1 : ℝ[X]) - X) (q := C (1/2))
    rw [natDegree_C] at h₂
    exact natDegree_mul_le.trans (by omega)
  · intro x
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C, he, he']
    rw [mul_add, mul_left_comm c, Complex.add_re, Complex.mul_re ((_ : ℝ) : ℂ), Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [map_add, derivative_mul, derivative_mul, map_sub, derivative_one, derivative_X,
      derivative_C]
    simp [hd, he', mul_add, Complex.add_re]
    ring

theorem linear (hn : 0 < n) (u v : ℂ) :
    Endpoint n (fun t => u + t * v) v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa using (const m u).next (const m v)

theorem markov (hf : Endpoint n f d) {B : ℝ} (hB : 0 < B)
    (h : ∀ t : ℝ, t ∈ Set.Icc 0 1 → ‖f t‖ ≤ B) :
    ‖d‖ ≤ 2 * (n : ℝ)^2 * B := by
  by_cases h0 : d = 0
  · subst d
    simp only [norm_zero]
    positivity
  have hd := norm_pos_iff.mpr h0
  let c := -conj d / (‖d‖ * B : ℝ)
  obtain ⟨p, hp, he, hp'⟩ := hf c
  have hc : ‖c‖ * B = 1 := by
    rw [show c = _ from rfl, norm_div, norm_neg, Complex.norm_conj,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ‖d‖ * B)]
    field_simp
  have hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1 := by
    intro x hx
    rw [he]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    obtain ⟨hx, hx'⟩ := hx
    exact (mul_le_mul_of_nonneg_left (h _ ⟨by linarith, by linarith⟩)
      (norm_nonneg _)).trans hc.le
  have hext := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k := 1) (x := 1) le_rfl ((degree_le_natDegree).trans (Nat.cast_le.mpr hp)) hb
  rw [Function.iterate_one, Chebyshev.derivative_T_eval_one, hp', Int.cast_natCast] at hext
  have heq : c * d = ((-‖d‖ / B : ℝ) : ℂ) := by
    unfold c
    rw [div_mul_eq_mul_div, neg_mul, Complex.conj_mul']
    push_cast
    field_simp
  rw [heq, Complex.ofReal_re] at hext
  field_simp at hext
  linarith

end Endpoint

variable {S V : Type} [DecidableEq S] [AddCommGroup V] [Module ℂ V]
  {s : Finset S} {f : (S → V) → ℂ}

theorem endpoint (hf : Along s f) (R : S → V) (D : V) :
    Endpoint s.card (fun t => f (perturb s R D t)) (marked s f D R) := by
  induction s using Finset.induction_on generalizing R with
  | empty =>
    have h (t : ℂ) : perturb ∅ R D t = R := by funext i; simp [perturb]
    simpa [h, marked] using (Endpoint.const 0 (f R))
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

/-- The exact constant in the scalar form of the marked-response bound. -/
theorem marked_bound (hf : Along s f) (hs : 0 < s.card)
    (R : S → V) (X D : V) (hR : ∀ i ∈ s, R i = X) (u v : ℂ)
    {B : ℝ} (hB : 0 < B)
    (h : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      ‖f (perturb s R (D - X) t) - (u + t * (v - u))‖ ≤ B) :
    ‖marked s f D R - v - ((s.card : ℂ) - 1) * u‖ ≤
      (2 * (s.card : ℝ)^2 + s.card) * B := by
  have h₁ := ((endpoint hf R (D-X)).sub (Endpoint.linear hs u (v-u))).markov hB h
  have h₀ : ‖f R - u‖ ≤ B := by simpa using h 0 (by simp)
  have he : marked s f X R = (s.card : ℂ) * f R := by
    unfold marked
    rw [Finset.sum_congr rfl (g := fun _ => f R) (fun i hi => by
      rw [← hR i hi, update_eq_self]), Finset.sum_const, nsmul_eq_mul]
  have hm : marked s f (D-X) R = marked s f D R - s.card * f R := by
    simpa [sub_eq_add_neg, he] using hf.add_smul R D X (-1)
  rw [hm] at h₁
  rw [show marked s f D R - v - ((s.card : ℂ) - 1) * u =
    (marked s f D R - s.card * f R - (v - u)) + s.card * (f R - u) by ring, add_mul]
  exact (norm_add_le ..).trans <| add_le_add h₁ (by
    rw [norm_mul, Complex.norm_natCast]; gcongr)

end QuantumSwitch.Accuracy.Allocation
