import Accuracy.Optimal.Moderate.DistinctCost
import Accuracy.Optimal.Moderate.CoincidentCost

/-! # All derivatives preceding the last marked first-stage site -/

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

def early (X Y : Finset (Fin n)) (V : Fin n → Pair k → Flow M C) :=
  ∑ t ∈ X, T.close t (T.entries (prior Y t) V)

theorem entries_earlier (h : ∀ s ∈ Y, T.Change s F (V s)) (hst : t ≤ s) (l : Pair k) :
    T.earlier s (T.entries (prior Y t) V l) := by
  refine T.sum_cut _ fun q _ => ?_
  exact (T.open_local Y t l q).keeps hst (T.derivative_earlier h hst q)

theorem early_zero (X : Finset (Fin n)) (hG : T.Source G)
    (h : ∀ s ∈ Y, T.Change s F (V s)) :
    overlap (G (T.final C)) (T.early X Y V (T.final C)) = 0 := by
  rw [early,Finset.sum_apply,overlap_sum_right]
  exact Finset.sum_eq_zero fun t _ =>
    (T.close_pulse (U := T.entries (prior Y t) V) (t := t)
      (fun s hts => T.entries_earlier h hts)).vanishes (hG.early t)

theorem entries_score (Y : Finset (Fin n)) (V : Fin n → Pair k → Flow M C)
    (t : Fin n) (l : Pair k) :
    T.score (T.head t (T.entries (prior Y t) V l)) ≤
      2 * (2 * (T.score (T.head t (∑ s ∈ prior Y t, T.changeLast Y V s l)) +
        T.score (T.head t (∑ s ∈ prior Y t, T.markLast Y V s l))) +
        T.score (T.head t (∑ s ∈ prior Y t, T.coincident V s l))) := by
  rw [entries_prior,map_add,map_add]
  exact (T.score_add _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (T.score_add _ _) le_rfl) (by norm_num))

def earlyCost :=
  (k : ℝ)⁻¹ * (2 * (2 * (T.changeBound + T.markBound) + T.coincidentBound))

theorem early_score (hXY : Disjoint X Y) (hF : T.Source F)
    (h : ∀ s ∈ Y, T.Change s F (V s)) :
    T.score (T.early X Y V) ≤ T.earlyCost := by
  refine (T.close_total X (V := fun t => T.entries (prior Y t) V)
    (fun t _ s hts => T.entries_earlier h hts)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun l _ =>
    T.entries_score Y V t l) ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (T.last_change hXY hF h) (T.last_mark hXY hF h))
      (by norm_num)) (T.coincident_score X hF h)) (by norm_num)

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
