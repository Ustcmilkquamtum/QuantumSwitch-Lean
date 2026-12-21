import Accuracy.Optimal.Moderate.Answer
import Accuracy.Optimal.Moderate.ProbeOut

/-! # Output identities in each purified record -/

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

abbrev inject (C : Protocol k n) := purify M C T.D

variable (i : (T.final C).Index) (x : Pairs n k)
    (a : M.Memory ((T.final C).state i))

theorem inject_piece (N : CMatrix (Visible k)) (v : State C) :
    (T.final C).piece i x a (T.inject C (outMap C (Private k) (Fin k) N v)) =
      outMap C (Private k) (Fin k) N ((T.final C).piece i x a (T.inject C v)) := by
  rw [inject,purify_eq,← after_base]
  rfl

theorem probe_piece (X Y : Finset (Fin n)) (q : Pair k) (N : CMatrix (Visible k)) (v : State C) :
    (T.final C).piece i x a (T.probe C X Y q (outMap C (Private k) (Fin k) N v)) =
      outMap C (Private k) (Fin k) N ((T.final C).piece i x a (T.probe C X Y q v)) := by
  rw [T.probe_out]
  rfl

theorem return_piece (q : Pair k) (F : Flow M C) :
    (T.final C).piece i x a (unit target q F (T.final C)) =
      endOut C (unitEntry q) ((T.final C).piece i x a (F (T.final C))) :=
  unit_target (C := C) q ((T.final C).part i (F (T.final C))) x a

theorem keep_through (X Y : Finset (Fin n)) (q : Pair k) (b : Bit) (W : Basis k)
    (c : Bit) (u v : State C) :
    overlap (T.inject C (Moderate.keep C b W c u)) (T.probe C X Y q v) =
      overlap (T.probe C X Y q.swap u) (T.inject C (Moderate.keep C b W c v)) := by
  rw [← T.probe_adjoint]
  rw [Ensemble.overlap_pieces,Ensemble.overlap_pieces]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun a _ => ?_
  simp only [Moderate.keep,LinearMap.add_apply,inFrame,quiet,map_add,T.inject_piece,T.probe_piece]
  exact (keep_self b W c _ _).symm

def withAnswer (C : Protocol k n) (X Y : Finset (Fin n)) (q : Pair k) (v : State C) :=
  unit target q (T.bothEnds X Y q (Flow.base M v)) (T.final C)

theorem bridge_through (X Y : Finset (Fin n)) (q : Pair k) (b : Bit) (W : Basis k)
    (c d : Bit) (u v : State C) :
    overlap (T.inject C (outMap C (Private k) (Fin k) (bridge b W d c q.swap) u))
      (T.probe C X Y q v) =
      overlap (T.inject C (compress C b W c u))
        (T.withAnswer C X Y q (compress C b W d v)) := by
  rw [Ensemble.overlap_pieces,Ensemble.overlap_pieces]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun a _ => ?_
  rw [withAnswer,T.return_piece]
  change _ = overlap _ (endOut C (unitEntry q)
    ((T.final C).piece i x a (T.probe C X Y q (compress C b W d v))))
  rw [compress,compress,T.inject_piece,T.inject_piece,T.probe_piece]
  exact bridge_pair b W c d q _ _

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
