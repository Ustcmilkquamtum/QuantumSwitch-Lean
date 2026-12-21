import Accuracy.Optimal.Moderate.After

/-! # Moving a visible operation through the physical derivative test -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Flow

variable {F G H : Flow M C} {i j : Site n} {p q : Pair k}

variable [NeZero k]

omit [NeZero k] in
theorem unit_target [Fintype A] [DecidableEq A] (q : Pair k) (U : Batch C A)
    (x : Pairs n k) (a : A) :
    entry (unitEdit C target q A U) x a = endOut C (unitEntry q) (entry U x a) := by
  funext ⟨r,h,y,c,d,b,o⟩
  let z := unpair (fun i : Option (Fin n) => i.elim (r,o) x)
  have he : atPair (update z target q.2) = x := by
    funext j
    simp only [atPair,update_of_ne (show half j ≠ target by simp [half,target]),
      update_of_ne (show stored j ≠ target by simp [stored,target])]
    rfl
  change cell target q.1 q.2 (wire C A U) (z,a,h,y,c,d,b) = _
  rw [cell_apply,endOut_apply]
  simp only [show z target = o from rfl,wire,wave_apply,he,update_self,
    update_of_ne (show ref ≠ (target : Site n) by simp [ref,target])]
  by_cases h' : o = q.1
  · simp [unitEntry,Prod.ext_iff,h',ite_mul]; rfl
  · simp [unitEntry,Prod.ext_iff,h',Ne.symm h']

end Flow

namespace Ensemble

def piece (E : Ensemble M C) (i : E.Index) (x : Pairs n k) (a : M.Memory (E.state i)) :
    E.Slice →ₗ[ℂ] State C where
  toFun v := entry (E.part i v) x a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem overlap_pieces (E : Ensemble M C) (u v : E.Slice) :
    overlap u v = ∑ i, ∑ x, ∑ a, overlap (E.piece i x a u) (E.piece i x a v) := by
  rw [E.split_pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sheet_overlap]
  exact Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _

end Ensemble

namespace Trial

variable [NeZero k] (T : Trial M)
open Flow

theorem after_both (X Y : Finset (Fin n)) (q : Pair k) (N : CMatrix (Visible k)) (F : Flow M C) :
    after N (T.bothEnds X Y q F) = T.bothEnds X Y q (after N F) := by
  have hs (s : Fin n) := after_unit (C := C) (M := M) N (show stored s ≠ target by simp [stored,target])
  have ht (s : Fin n) := after_centered (C := C) (M := M) N (show half s ≠ target by simp [half,target])
  simp only [both_apply,close,head,firstBell_apply,open_apply,edge,mark_apply,map_sum,map_smul,
    after_gate,after_unit N (show (ref : Site n) ≠ target by simp [ref,target]),
    hs,ht]

theorem probe_out (X Y : Finset (Fin n)) (q : Pair k) (N : CMatrix (Visible k)) (u : State C) :
    T.probe C X Y q (outMap C (Private k) (Fin k) N u) =
      after N (T.bothEnds X Y q (Flow.base M u)) (T.final C) := by
  rw [T.after_both]
  change T.bothEnds X Y q (Flow.base M _) (T.final C) = _
  apply Flow.at_ext
  intro F
  rw [T.both_adjoint,T.both_adjoint,after_base]

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
