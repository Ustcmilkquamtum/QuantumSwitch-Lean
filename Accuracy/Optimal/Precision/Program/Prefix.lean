import Accuracy.Optimal.Precision.Program.Rollout
import Accuracy.Optimal.Precision.Program.Epoch
import Accuracy.Optimal.Precision.ProgramPrice
import Accuracy.Optimal.Precision.TestControl

/-!
# Prefix through the current A query

The formal matrix argument U is used only in B calls before the cut.
It need not be unitary.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

open Transcript World PhysicalPlan

variable [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K) (p : Trial K)
    (s : Fin q) (c e : Bit)

def priorRun (U : CMatrix (Data k)) (t : Fin (q+1)) : (S.staged C a).live t → ℂ :=
  (S.law C a F).run (S.law C a F).A ((S.staged C a).second (freshBox F U))
    ((S.staged C a).seed ((S.staged C a).start p)) t

def through (U : CMatrix (Data k)) : (S.staged C a).mid s → ℂ :=
  (S.law C a F).A s *ᵥ priorRun S C a F p U s.castSucc

def stock (g : Bit) (w : Fin k → ℂ) (t : Fin (q+1)) : CMatrix ((S.staged C a).live t) :=
  lift (Transcript k t.val t.val) ((S.staged C a).deck.live t)
    (live S (Setting.select q a) g w t)

def afterA (g : Bit) (w : Fin k → ℂ) : CMatrix ((S.staged C a).mid s) :=
  lift (Transcript k (s.val+1) s.val) ((S.staged C a).deck.gate s).firstWire
    (mid S (Setting.select q a) g w s)

theorem roll_A (g : Bit) (w : Fin k → ℂ) :
    Iso.back ((S.law C a F).A s) (afterA S C a s g w) ≤ stock S C a g w s.castSucc := by
  let L := S.staged C a
  exact rollout_A (Y := (L.deck.gate s).firstWire) (snocA k s.val s.val)
    ((L.deck.gate s).firstCall (boxA S.G S.O F)) (L.tapes.A s)
    ((L.deck.gate s).firstCall_iso (boxA_iso S.G S.O F)) (step_A S (Setting.select q a) g w s).le

theorem roll_B (g : Bit) (hr : k ≤ R) (hw : lengthSq w = 1) :
    Iso.back ((S.staged C a).second (freshBox F (F.U.val * groupShift g w (1/13))) s)
      (stock S C a g w s.succ) ≤ afterA S C a s g w := by
  let L := S.staged C a
  exact rollout_B (X := (L.deck.gate s).firstWire) (snocB k (s.val+1) s.val)
    ((L.deck.gate s).secondCall (freshBox F (F.U.val * groupShift g w (1/13)))) (L.tapes.B s)
    (secondCall_le (L.deck.gate s) F g hw)
    (value_nonneg (S.openedMid (Setting.select q a) s).epoch g S.positive hw)
    (step_B S (Setting.select q a) g hr hw s)

theorem test_back {X Y : Type} [Fintype X] [Fintype Y]
    {T : Matrix Y X ℂ} {A : CMatrix Y} {B : CMatrix X} (h : Iso.back T A ≤ B)
    (v : X → ℂ) : testReal A (T *ᵥ v) ≤ testReal B v := by
  rw [testReal,testReal,overlap_apply,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact testReal_mono h v


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
