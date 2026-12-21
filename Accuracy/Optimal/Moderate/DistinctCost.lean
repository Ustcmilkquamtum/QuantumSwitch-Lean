import Accuracy.Optimal.Moderate.Distinct

/-! # Paying the first-stage Bell sum after extending the distinct-site terms -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Trial

variable [NeZero k] (T : Trial M)
open Flow

variable {F G : Flow M C} {U : Pair k → Flow M C}

variable {J X Y : Finset (Fin n)} {V : Fin n → Pair k → Flow M C}

def distinctBound (x : ℝ) := T.aggregate (n*x) (k^2*(n^2 * distinctCost k n))

theorem distinct_bound {x : ℝ} (hXY : Disjoint X Y) (hx : 0 ≤ x)
    (hp : ∀ s ∈ Y, ∀ l, T.pulse s (V s l))
    (hm : ∀ s ∈ Y, ∑ l, T.score (V s l) ≤ x)
    (hc : ∀ s ∈ Y, ∀ l, T.risk 0 (V s l) (distinctCost k n)) :
    ∑ t ∈ X, ∑ l, T.score (T.head t (∑ s ∈ prior Y t, V s l)) ≤ T.distinctBound x := by
  refine le_trans (Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun l _ =>
    T.extend (U := fun s => V s l) (Finset.disjoint_left.mp hXY ht)
      (fun s hs => hp s hs l)) ?_
  have he (l : Pair k) : T.risk 0 (∑ s ∈ Y, V s l) (n^2 * distinctCost k n) :=
    T.risk_sum (by unfold distinctCost; positivity) (fun s hs => hc s hs l)
  refine (T.all_first X he).trans (T.aggregate_mono ?_ _)
  have hh (l : Pair k) : T.score (∑ s ∈ Y, V s l) = ∑ s ∈ Y, T.score (V s l) :=
    T.score_sum Y (fun s hs => hp s hs l)
  simp only [hh]
  rw [Finset.sum_comm]
  exact sum_bound hx hm

def changeBound := T.distinctBound (T.p / k * T.openCost)
def markBound := T.distinctBound (T.p * (n * (T.p * k)))

theorem last_change (hXY : Disjoint X Y) (hF : T.Source F)
    (h : ∀ s ∈ Y, T.Change s F (V s)) :
    ∑ t ∈ X, ∑ l, T.score (T.head t (∑ s ∈ prior Y t, T.changeLast Y V s l)) ≤
      T.changeBound :=
  T.distinct_bound (V := T.changeLast Y V) hXY (mul_nonneg (div_nonneg T.hp (by positivity)) T.open_nonneg)
    (fun s hs => T.change_pulse _ (h s hs))
    (fun s hs => T.change_total _ hF (h s hs))
    (fun s hs => T.change_risk _ (h s hs))

theorem last_mark (hXY : Disjoint X Y) (hF : T.Source F)
    (h : ∀ s ∈ Y, T.Change s F (V s)) :
    ∑ t ∈ X, ∑ l, T.score (T.head t (∑ s ∈ prior Y t, T.markLast Y V s l)) ≤
      T.markBound :=
  T.distinct_bound (V := T.markLast Y V) hXY (mul_nonneg T.hp (mul_nonneg (by positivity) (mul_nonneg T.hp (by positivity))))
    (fun s _ => T.mark_pulse h s)
    (fun s _ => T.mark_total hF h s)
    (fun s _ => T.mark_risk h s)

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
