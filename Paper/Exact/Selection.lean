import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Extracting the selected-call polynomial coefficient (Corollary S2.2)

We parametrize a physical mixture by (1 − t) I + t A, t ∈ [0,1].
The coefficient of t is the sum of the single-occurrence differences.
This is the change of variable t ↦ t/(1+t) in the paper's homogeneous
identity. All polynomial comparisons are made after arbitrary linear tests.
-/

noncomputable section
namespace QuantumSwitch.Paper.Exact

open Function Polynomial

variable {S V W : Type} [DecidableEq S]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def blend (x y : V) (t : ℂ) := x + t • (y - x)

def vary (s : Finset S) (R : S → V) (y : V) (t : ℂ) (i : S) :=
  if i ∈ s then blend (R i) y t else R i

/-- Affinity is needed separately in the selected slots, with arbitrary
independent fillings in the other slots. -/
def SeparatelyAffine (s : Finset S) (f : (S → V) → W) : Prop :=
  ∀ i ∈ s, ∀ (R : S → V) (x y : V) (t : ℂ),
    f (update R i (blend x y t)) = blend (f (update R i x)) (f (update R i y)) t

private theorem vary_zero (s : Finset S) (R : S → V) (y : V) : vary s R y 0 = R := by
  funext i
  simp [vary, blend]

private theorem vary_insert {s : Finset S} {i : S} (_hi : i ∉ s) (R : S → V) (y : V) (t : ℂ) :
    vary (insert i s) R y t = update (vary s R y t) i (blend (R i) y t) := by
  funext j
  by_cases h : j = i
  · subst j; simp [vary]
  · simp [vary, h]

private theorem vary_update {s : Finset S} {i : S} (hi : i ∉ s) (R : S → V)
    (x y : V) (t : ℂ) :
    vary s (update R i x) y t = update (vary s R y t) i x := by
  funext j
  by_cases h : j = i
  · subst j; simp [vary, hi]
  · simp [vary, h]

private theorem interpolate {s : Finset S} {f : (S → V) → W}
    (hf : SeparatelyAffine s f) (R : S → V) (y : V) (L : W →ₗ[ℂ] ℂ) :
    ∃ p : Polynomial ℂ,
      (∀ t, p.eval t = L (f (vary s R y t))) ∧
      p.coeff 0 = L (f R) ∧
      p.coeff 1 = ∑ i ∈ s, (L (f (update R i y)) - L (f R)) := by
  induction s using Finset.induction_on generalizing R with
  | empty =>
    refine ⟨C (L (f R)), ?_, ?_, ?_⟩
    · intro t
      rw [eval_C, show vary ∅ R y t = R from by funext i; simp [vary]]
    · simp
    · simp
  | @insert i s hi ih =>
    have hs : SeparatelyAffine s f :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    obtain ⟨p, hp, hp0, hp1⟩ := ih hs R
    obtain ⟨q, hq, hq0, _⟩ := ih hs (update R i y)
    refine ⟨p + X * (q - p), ?_, ?_, ?_⟩
    · intro t
      rw [eval_add, eval_mul, eval_X, eval_sub, hp, hq, vary_insert hi,
        hf i (Finset.mem_insert_self _ _), vary_update hi,
        ← vary_update hi R (R i), update_eq_self]
      simp [blend]
    · rw [coeff_add, coeff_X_mul_zero, add_zero, hp0]
    · rw [coeff_add, show 1 = 0 + 1 by rfl, coeff_X_mul, coeff_sub, hp0, hq0,
        Finset.sum_insert hi]
      rw [show 0 + 1 = 1 by rfl, hp1, add_comm]

/-- An affine homogeneous-input prediction fixes the sum of every
one-site substitution. The conclusion is an identity in the output
space, e.g. the full matrix map, before taking any input state. -/
theorem select_single {s : Finset S} {f : (S → V) → W}
    (hf : SeparatelyAffine s f) (R : S → V) (y : V) (B : W)
    (hc : ∀ t : ℝ, t ∈ Set.Icc 0 1 → f (vary s R y t) = blend (f R) B t) :
    (∑ i ∈ s, f (update R i y)) = B + ((s.card : ℂ) - 1) • f R := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  obtain ⟨p, hp, _, hp1⟩ := interpolate hf R y L
  have eq : p = C (L (f R)) + X * C (L B - L (f R)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hInf : (Complex.ofReal '' Set.Icc 0 1).Infinite :=
      (Set.Icc_infinite (by exact zero_lt_one : (0 : ℝ) < 1)).image Complex.ofReal_injective.injOn
    refine hInf.mono ?_
    rintro _ ⟨t, ht, rfl⟩
    change Polynomial.eval (t : ℂ) p = Polynomial.eval (t : ℂ) _
    rw [hp, hc t ht]
    simp [blend]
  rw [eq, coeff_add, coeff_X_mul, coeff_C_zero, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul] at hp1
  simp only [coeff_C, one_ne_zero, ite_false, zero_add] at hp1
  simp only [map_sub, map_sum, map_add, map_smul, smul_eq_mul]
  rw [show ∑ i ∈ s, L (f (update R i y)) = L B - L (f R) + (s.card : ℂ) * L (f R)
    from sub_eq_iff_eq_add.mp hp1.symm]
  ring

def filled (A B : Finset S) (z x y : V) (s : S) : V :=
  if s ∈ A then x else if s ∈ B then y else z

private theorem sum_affine {A B : Finset S} (hdis : Disjoint A B)
    {f : (S → V) → W} (hf : SeparatelyAffine B f) (x : V) :
    SeparatelyAffine B (fun R => ∑ i ∈ A, f (update R i x)) := by
  intro j hj R u v t
  simp only [blend, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hne : j ≠ i := fun e => Finset.disjoint_left.mp hdis hi (e ▸ hj)
  rw [update_comm hne, update_comm (f := R) hne u, update_comm (f := R) hne v]
  exact hf j hj (update R i x) u v t

/-- The mixed linear coefficient in the two independent mixture
parameters. No symmetry is assumed of the individual named calls. -/
theorem select_pair {A B : Finset S} (hdis : Disjoint A B)
    {f : (S → V) → W} (hA : SeparatelyAffine A f) (hB : SeparatelyAffine B f) (z x y : V)
    (I X Y T : W)
    (hc : ∀ u v : ℝ, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 →
      f (filled A B z (blend z x u) (blend z y v)) =
        blend (blend I Y v) (blend X T v) u) :
    (∑ i ∈ A, ∑ j ∈ B, f (filled {i} {j} z x y)) =
    T + ((B.card : ℂ) - 1) • X + ((A.card : ℂ) - 1) • Y +
      (((A.card : ℂ) - 1) * ((B.card : ℂ) - 1)) • I := by
  let R : S → V := fun _ => z
  let g : (S → V) → W := fun D => ∑ i ∈ A, f (update D i x)
  have zeroIn : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have along (v : ℝ) (hv : v ∈ Set.Icc 0 1) :
      g (vary B R y v) = blend X T v + ((A.card : ℂ) - 1) • blend I Y v := by
    have hcurve (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
        f (vary A (vary B R y v) x u) = blend (blend I Y v) (blend X T v) u := by
      rw [← hc u v hu hv]
      congr 1
      funext s
      by_cases hs : s ∈ A
      · have hsB := Finset.disjoint_left.mp hdis hs
        simp [vary, filled, hs, hsB, R]
      · simp [vary, filled, hs, R]
    have e0 : f (vary B R y v) = blend I Y v := by
      have eh := hcurve 0 zeroIn
      simpa [vary_zero, blend] using eh
    rw [← e0]
    exact select_single hA (vary B R y v) x (blend X T v)
      (by intro u hu; rw [hcurve u hu, e0])
  have eg : g R = X + ((A.card : ℂ) - 1) • I := by
    simpa [vary_zero, blend] using along 0 zeroIn
  have curve (v : ℝ) (hv : v ∈ Set.Icc 0 1) :
      g (vary B R y v) = blend (g R) (T + ((A.card : ℂ) - 1) • Y) v := by
    rw [along v hv, eg]
    unfold blend
    module
  have e := select_single (sum_affine hdis hB x) R y _ curve
  change (∑ j ∈ B, g (update R j y)) =
      _ + ((B.card : ℂ) - 1) • g R at e
  rw [eg] at e
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ B, g (update R j y) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      congr 1
      funext s
      by_cases hi : s = i
      · subst s; simp [filled]
      · by_cases hj : s = j
        · subst s; simp [filled, hi]
        · simp [filled, hi, hj, R]
    _ = _ := by rw [e]; module

end QuantumSwitch.Paper.Exact
