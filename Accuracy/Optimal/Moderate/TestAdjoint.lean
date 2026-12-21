import Accuracy.Optimal.Moderate.Purify

/-! # Adjoint and trace cancellation for the two-ended observable -/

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

theorem edge_adjoint (s : Fin n) (l q : Pair k) (F G : Flow M C) :
    overlap (F E) (T.edge s l q G E) = overlap (T.edge s l.swap q.swap F E) (G E) :=
  mark_adj _ _ _ _ _ _

theorem segment_adjoint (h : s ≠ t) (l q : Pair k) (F G : Flow M C) :
    overlap (F E) (centered (half t) l (T.head t (T.edge s l q G)) E) =
      overlap (centered (half t) l.swap (T.head t (T.edge s l.swap q.swap F)) E) (G E) := by
  rw [centered_adj,firstBell_adj,T.edge_adjoint]
  rw [mark_firstBell _ _ h,mark_centered _ h,centered_firstBell]

theorem both_adjoint (X Y : Finset (Fin n)) (q : Pair k) (F G : Flow M C) :
    overlap (F E) (T.bothEnds X Y q G E) =
      overlap (T.bothEnds X Y q.swap F E) (G E) := by
  simp only [both_apply,close,open_apply,map_sum,Finset.sum_apply,overlap_sum_right,
    overlap_sum_left]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv => rhs; rw [← (Equiv.prodComm (Fin k) (Fin k)).sum_comp]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s hs => ?_
  exact T.segment_adjoint (mem_prior.mp hs).2.ne _ _ F G

theorem both_trace (X Y : Finset (Fin n)) (F : Flow M C) :
    ∑ i, T.bothEnds X Y (i,i) F = 0 := by
  simp only [both_apply,close,open_apply,map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [← map_sum,edge,mark_apply,centered_sum,map_zero]

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
