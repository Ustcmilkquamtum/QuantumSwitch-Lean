import Accuracy.Optimal.Moderate.Assembled

/-!
# Physical fillings, with a possibly different frame at each occurrence

The first-row bounds are uniform in this extra freedom. This allows a
one-site variation without conditioning on a later instrument outcome.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} [NeZero k] {p : ℝ}

structure Placing (k n : ℕ) where
  p : ℝ
  hp : 0 ≤ p
  hu : p ≤ 1
  D : Fin n → Geometry k
  V : Fin n → Basis k

namespace Placing

def regular (hp : 0 ≤ p) (hu : p ≤ 1) (A B : Location k n) : Placing k n where
  p := p
  hp := hp
  hu := hu
  D t := if t ∈ B.slots then B.G else A.G
  V t := if t ∈ B.slots then B.V else A.V

variable (P : Placing k n)

def filling : Base (Wire k) (Private k) n where
  family t := query (P.D t).L P.p (P.V t)
  iso t := query_isometry (P.D t) P.hp P.hu (P.V t)

def input (C : Protocol k n) (b c : Bit) : State C :=
  trajectory C P.filling.family b c

theorem input_weight (C : Protocol k n) (b c : Bit) : weight (P.input C b c) = 1 :=
  trajectory_weight C P.filling b c

theorem regular_input (hp : 0 ≤ p) (hu : p ≤ 1) (A B : Location k n)
    (C : Protocol k n) (b c : Bit) :
    (regular hp hu A B).input C b c = full C p A B b c := by
  have h : (regular hp hu A B).filling.family = fills p A B := by
    funext s
    by_cases hs : s ∈ B.slots <;> simp [regular,filling,fills,hs]
  rw [input,h,full]

variable (M : Machine k n) {C : Protocol k n}
    [DecidableEq (Space C (Private k) (Fin k))]

abbrev privateRun (C : Protocol k n) (m : ℕ) := Ensemble.run M C P.D m

theorem moment {m : ℕ} (hm : m ≤ n) (b c d : Bit) (H : Option Bool) (r : ℕ) :
    (P.privateRun M C m).moment d H r (P.input C b c) ≤
      growth (costs H k (rate P.p d / 4)) m r := by
  have h := Ensemble.prefix_moment M P.hp
    (D := P.D) (b := P.filling) (fun s => ⟨P.V s,rfl⟩)
    (trajectory_mem C P.filling b c) d H hm r
  rw [trajectory_weight C P.filling,mul_one] at h
  exact h

theorem moment_after {m : ℕ} (hm : m ≤ n) {N : CMatrix (Visible k)} (hN : Bound 1 N)
    (b c d : Bit) (H : Option Bool) (r : ℕ) :
    (P.privateRun M C m).moment d H r
      (outMap C (Private k) (Fin k) N (P.input C b c)) ≤
      growth (costs H k (rate P.p d / 4)) m r :=
  (Ensemble.run_terminal_moment M P.D m hN (P.input C b c) d H r).trans
    (P.moment M hm b c d H r)

def AdmissibleCap (d : Bit) (h : ℕ) : Prop :=
  2*k ≤ h+1 ∧ 64 * n * rate P.p d ≤ (k : ℝ) * (h + 1 : ℝ)

theorem sym_bound {m : ℕ} (hm : m ≤ n) {N : CMatrix (Visible k)} (hN : Bound 1 N)
    (b c d : Bit) (whole : Bool) {h : ℕ} (hh : P.AdmissibleCap d h) :
    (P.privateRun M C m).moment d (some whole) (h+1)
      (outMap C (Private k) (Fin k) N (P.input C b c)) ≤ Real.exp (-(k : ℝ)) := by
  refine (P.moment_after M hm hN b c d (some whole) (h+1)).trans ?_
  refine sym_tail (rate_nonneg P.hp d) (NeZero.pos k) hh.1 ?_
  rw [Nat.cast_succ]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num))
    (rate_nonneg P.hp d)).trans hh.2

theorem count_bound {m : ℕ} (hm : m ≤ n) {N : CMatrix (Visible k)} (hN : Bound 1 N)
    (b c d : Bit) {r : ℕ} (hr : 4*k ≤ r) (hn : (n : ℝ) * rate P.p d ≤ r) :
    (P.privateRun M C m).moment d none r (outMap C (Private k) (Fin k) N (P.input C b c)) ≤
      Real.exp (-(k : ℝ)) := by
  refine (P.moment_after M hm hN b c d none r).trans ?_
  exact count_tail (rate_nonneg P.hp d) (NeZero.pos k) hr
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (rate_nonneg P.hp d)).trans hn)

end Placing


end QuantumSwitch.Accuracy.Optimal.Moderate
