import Accuracy.Allocation.Physical.LateTrace
import Accuracy.Allocation.Physical.Return

/-! # Exact cancellation of the late erasures on the unprojected experiment -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Score
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {Z : CMatrix (Pair I)}
  (C : Layout I T) (G : Tracks I T)

def flagInput (x : G.J) (Z : CMatrix (Pair I)) (c : Color) (u l : I)
    (w : (G.get x).front.letters) :=
  bellScale I • (bellScale I • (G.get x).fed Z (C.F l) (C.E c u) w)

theorem opened_join (x : G.J) (j : (G.get x).back.J) (α : Pair I) (c : Color)
    (w : (G.get x).front.letters) (v : ((G.get x).back.get j).letters)
    (k : T.controlled) (l : I) :
    opened C (record G Z) c ⟨x,j⟩ (α,join w v) (k,l) =
      ((G.get x).forward Z j v * flagInput C G x Z c α.2 l w) k (0,C.D c α.1) := by
  change bellScale I * (bellScale I * ((G.get x).operator Z 1 1 j (join w v)
    (Matrix.single (C.F l) (C.E c α.2) 1)) k (0,C.D c α.1)) = _
  rw [Stop.operator_join,flagInput,Matrix.mul_smul,Matrix.mul_smul]
  rfl

theorem late_identity {M : ℕ} (hv : G.Each fun P => P.Valid M) (hz : ‖Z‖ ≤ 1/2) :
    (∑ j, (late ((archive G).r j) ((archive G).u j) Z * opened C (record G Z) 1 j *
      (opened C (record G Z) 0 j)ᴴ).trace) = 0 := by
  rw [archive_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [trace_late (T := T)]
  rw [move4]
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun w _ =>
    Finset.sum_eq_zero fun β _ => Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  simp only [opened_join C G]
  exact Stop.marked_contraction (P := G.get x) (hv x).sound hz α β
    (flagInput C G x Z 0 α.2 l w) (flagInput C G x Z 1 β.2 l w)
    (0,C.D 0 α.1) (0,C.D 1 β.1)

end QuantumSwitch.Accuracy.Allocation.Physical
