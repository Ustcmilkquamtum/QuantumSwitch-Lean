import Accuracy.Optimal.Precision.PanelPositive
import Accuracy.Optimal.Precision.TestExtend

/-! # The positive tests are local at the end of their own slot -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared
open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (M : CMatrix (Release k))

theorem tile_left :
    (S.law C a F).filtration.Local (atA s+1) (S.tile C a true s M Z) := by
  let L := S.staged C a
  let P := Frozen.atLeft s (Frozen.constant L.tapes (atA s) M) Z
  have he : S.tile C a true s M Z = L.realize P := by
    rw [tile,boardA,L.left_shown,PhysicalPlan.realize]
    exact congrArg L.showControl (funext fun _ => (focusA_last s M Z).symm)
  rw [he]
  exact L.realize_local P S.G S.O F (by unfold atA; omega)

theorem tile_right :
    (S.law C a F).filtration.Local (atB s+1) (S.tile C a false s M Z) := by
  let L := S.staged C a
  let P := Frozen.atRight s (Frozen.constant L.tapes (atB s) M) Z
  have he : S.tile C a false s M Z = L.realize P := by
    rw [tile,boardB,L.right_shown,PhysicalPlan.realize]
    exact congrArg L.showControl (funext fun _ => (focusB_last s M Z).symm)
  rw [he]
  exact L.realize_local P S.G S.O F (by unfold atB; omega)

theorem Aline_local (b : Bit) (y z : Fin k) :
    (S.law C a F).filtration.Local (atA s+1) (S.Aline C a b s y z) := by
  rw [panel_A]
  exact S.tile_left C a F s 1 _

theorem Bline_local (b : Bit) (y z : Fin k) :
    (S.law C a F).filtration.Local (atB s+1) (S.Bline C a b s y z) := by
  rw [panel_B]
  exact S.tile_right C a F s 1 _

theorem refA_local :
    (S.law C a F).filtration.Local (atA s+1) (S.refA C a s) := by
  rw [rPanel_A]
  exact Filtration.Local.sum _ fun _ _ => Filtration.Local.sum _ fun _ _ =>
    S.tile_left C a F s _ _

theorem refB_local :
    (S.law C a F).filtration.Local (atB s+1) (S.refB C a s) := by
  rw [rPanel_B]
  exact Filtration.Local.sum _ fun _ _ => Filtration.Local.sum _ fun _ _ =>
    S.tile_right C a F s _ _

theorem Aline_nonneg (b : Bit) (v : Fin k → S.Evidence C a → ℂ) :
    0 ≤ testLine (S.Aline C a b s) v := by
  rw [panel_A]
  exact S.panel_nonneg C a s true b v

theorem Bline_nonneg (b : Bit) (v : Fin k → S.Evidence C a → ℂ) :
    0 ≤ testLine (S.Bline C a b s) v := by
  rw [panel_B]
  exact S.panel_nonneg C a s false b v

theorem refA_nonneg (v : S.Evidence C a → ℂ) :
    0 ≤ testReal (S.refA C a s) v := by
  rw [rPanel_A]
  exact S.ref_nonneg C a s true v

theorem refB_nonneg (v : S.Evidence C a → ℂ) :
    0 ≤ testReal (S.refB C a s) v := by
  rw [rPanel_B]
  exact S.ref_nonneg C a s false v

theorem atX_nonneg (v : Pair k → S.Evidence C a → ℂ) : 0 ≤ S.atX C a s v :=
  Finset.sum_nonneg (s := Finset.univ) fun x _ => S.Bline_nonneg C a s 0 (fun y => v (x,y))

theorem atY_nonneg (v : Pair k → S.Evidence C a → ℂ) : 0 ≤ S.atY C a s v :=
  Finset.sum_nonneg (s := Finset.univ) fun x _ => S.Bline_nonneg C a s 1 (fun y => v (x,y))

theorem atRef_nonneg (v : Pair k → S.Evidence C a → ℂ) : 0 ≤ S.atRef C a s v :=
  Finset.sum_nonneg fun _ _ => S.refB_nonneg C a s _

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
