import Accuracy.Optimal.Shared.Good.Apply
import Accuracy.Optimal.Shared.Good.Embed

/-! # The same cutoff applies to every physical replacement -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision Precision.PhysicalPlan

variable {K R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K) (isA : Bool)

theorem archive_test (P : CMatrix (Tape k q)) :
    1 - S.takeTape C a isA P =
      attach C (S.campaign a)
        (embed C (S.campaign a) (view (S.staged C a).display isA (1-P))) 1 := by
  rw [map_sub,view_one,embed_compl,embed_view,attach_neg]
  rfl

theorem one_change (P : CMatrix (Tape k q)) (hp : IsStarProjection P)
    {A r : ℝ} (hr : 0 ≤ r) (he : r ≤ A * Real.exp (-(k * load q k / A)))
    (hw : Iso.back ((S.campaign a).write (S.start a))
      (view (S.staged C a).display isA (1-P)) ≤ r • 1) :
    S.OneChange C a A isA P := by
  intro p F s M d hd hD
  rw [archive_test]
  refine (captured_test (S.capture C a) p _ _
    (embed_proj C _ (view_proj _ _ hp.one_sub)) (embed_bound C _ _ hw)).trans ?_
  apply (mul_le_mul_of_nonneg_left (raw_le (S.capture C a) p S.G S.O F s M hD) hr).trans
  exact (mul_le_mul_of_nonneg_right he hd).trans_eq (by ring)

end QuantumSwitch.Accuracy.Optimal.Shared.Good
