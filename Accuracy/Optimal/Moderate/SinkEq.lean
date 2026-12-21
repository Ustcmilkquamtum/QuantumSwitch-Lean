import Accuracy.Optimal.Moderate.Adjusted

/-! # Identifying the test with the centered cross term on each branch -/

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

def series (X Y : Finset (Fin n)) (F : Flow M C) :=
  ∑ t ∈ X, ∑ s ∈ prior Y t, T.segment t s F

theorem series_eq (X Y : Finset (Fin n)) (F : Flow M C) :
    T.series X Y F = (debit k : ℂ) • ∑ q, unit target q (T.bothEnds X Y q F) := by
  simp only [series,T.segment_eq,← Finset.smul_sum,both_apply,close,open_apply,map_sum]
  apply congrArg ((debit k : ℂ) • ·)
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact Finset.sum_comm

theorem sink_eq (X Y : Finset (Fin n)) (u v : State C) :
    (debit k : ℂ) * T.sink X Y u v =
      overlap (T.inject C u) (T.series X Y (Flow.base M v) (T.final C)) := by
  rw [T.series_eq,Pi.smul_apply,overlap_smul_right,Finset.sum_apply,overlap_sum_right]
  rfl

theorem view_series (X Y : Finset (Fin n)) (u v : State C) (E : Ensemble M C) (i : E.Index) :
    overlap (displayAt E i (Flow.base M u)) (displayAt E i (T.series X Y (Flow.base M v))) =
      crossAt (reversed X Y) (E.selected (T.event 0) i) (E.selected (T.event 1) i)
        (E.assembled i u) (E.assembled i v) := by
  rw [cross_reversed]
  simp only [series,map_sum,overlap_sum_right,T.segment_view,prior]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  split
  · rfl
  · exact overlap_zero_right _

theorem sink_cross (X Y : Finset (Fin n)) (u v : State C) :
    let E := T.final C
    (debit k : ℂ) * T.sink X Y u v =
      ∑ i, crossAt (reversed X Y) (E.selected (T.event 0) i) (E.selected (T.event 1) i)
        (E.assembled i u) (E.assembled i v) := by
  intro E
  rw [T.sink_eq,inject,purify_eq,display_overlap E (Flow.base M u) (T.series X Y (Flow.base M v))]
  exact Finset.sum_congr rfl fun _ _ => T.view_series X Y u v E _

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
