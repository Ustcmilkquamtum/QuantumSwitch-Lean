import Accuracy.Optimal.Precision.TraceCancel

/-!
# Orthogonal last positions for the paired derivative difference
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

abbrev markA := attach C (S.campaign a) ((S.paid C a c e).left s l m) Z
abbrev markB := attach C (S.campaign a) ((S.paid C a c e).right s l m) Z

abbrev deltaU := (S.staged C a).insertB S.G S.O F s (dB (U K) F c e l)
abbrev deltaB := (S.staged C a).insertB S.G S.O F s (dB (World.B K) F c e l)
abbrev deltaFirst := (S.staged C a).insertA S.G S.O F s (fixedA S.G S.O F c e l)
abbrev deltaLast := (S.staged C a).insertB S.G S.O F s (fixedB S.G S.O F c e l)

def defect :=
  S.deltaU C a F c e s l - (k:ℂ)⁻¹ •
    ∑ m, S.markB C a c e s l m 1 * S.deltaB C a F c e s m

theorem dark_insert :
    S.markB C a c e s l m 1 * S.deltaB C a F c e s m =
      ((S.law C a F).siteB s).insert (S.localDark C a F c e s l m) := by
  rw [markB,paid,show_right]
  let L := S.staged C a
  let H := L.rightOp (S.remembered C a) c e s l m 1
  have hc := (L.spectator H S.G S.O F).through s.succ
    (by rw [Fin.val_succ]; unfold atB; omega)
  exact ((S.law C a F).siteB s).insert_commute hc.direct
    (L.second (dB (World.B K) F c e m) s)

theorem defect_insert :
    S.defect C a F c e s l =
      ((S.law C a F).siteB s).insert (S.localDiff C a F c e s l) := by
  simp only [defect,dark_insert,localDiff]
  erw [map_sub,map_smul,map_sum]
  rfl

theorem defect_mark :
    (S.law C a F).filtration.Mark (atB s) (S.defect C a F c e s l) := by
  rw [defect_insert]
  exact ((S.law C a F).siteB s).blind (S.localDiff_pull C a F c e s l)

theorem deltaB_mark (h : c ≠ e) :
    (S.law C a F).filtration.Mark (atB s) (S.deltaB C a F c e s l) :=
  (S.staged C a).dark_B S.G S.O F s h l

theorem deltaFirst_mark :
    (S.law C a F).filtration.Mark (atA s) (S.deltaFirst C a F c e s l) :=
  (S.staged C a).corrected_A S.G S.O F s c e l

theorem deltaLast_mark (h : c ≠ e) :
    (S.law C a F).filtration.Mark (atB s) (S.deltaLast C a F c e s l) :=
  (S.staged C a).corrected_B S.G S.O F s h l

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
