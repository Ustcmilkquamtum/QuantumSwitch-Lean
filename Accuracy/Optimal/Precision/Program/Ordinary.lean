import Accuracy.Optimal.Precision.Program.Move

/-! # The ordinary normalized group extraction is paid by the A.Y Bell test -/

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

def readY (y z : Fin k) : ControlAt S C a s :=
  Frozen.constant (S.staged C a).tapes (atA s) (EX 1 y z)

def localBell : CMatrix ((S.staged C a).mid s) :=
  ∑ y, ∑ z, localEvent S C a s (readY S C a s y z) (columnUnit (y,z))

theorem ref_event :
    S.refA C a s =
      ∑ y, ∑ z, event S C a s (readY S C a s y z) (columnUnit (y,z)) := by
  simp only [Setting.refA,event,readY,Frozen.constant,conditioned_const]

theorem ref_move (v : (S.staged C a).mid s → ℂ) :
    S.refA C a s *ᵥ ((S.law C a F).between s *ᵥ v) =
      (S.law C a F).between s *ᵥ (localBell S C a s *ᵥ v) := by
  let D : Matrix (S.Evidence C a) ((S.staged C a).mid s) ℂ := (S.law C a F).between s
  change _ = D *ᵥ (localBell S C a s *ᵥ v)
  simp only [ref_event,localBell,Matrix.sum_mulVec,Matrix.mulVec_sum,carry]
  rfl

theorem ref_piece (v : (S.staged C a).mid s → ℂ) (z : IndexAt S C a s) :
    piece (localBell S C a s *ᵥ v) z = refereeBell k *ᵥ piece v z := by
  simp only [localBell,refereeBell,Matrix.sum_mulVec]
  funext j
  simp only [piece,Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_
  exact congrFun (split_event S C a s (readY S C a s y u) (columnUnit (y,u)) v z) j

theorem ref_cost :
    (k:ℝ) * (∑ z : IndexAt S C a s, weight (extracted S C a s z e (actual S C a F p s))) ≤
      testReal (S.refA C a s) (S.state C a F p) := by
  have he : testReal (S.refA C a s) (S.state C a F p) =
      testReal (localBell S C a s) (actual S C a F p s) := by
    erw [actual_output S C a F p s,testReal,ref_move,overlap_apply,
      Matrix.mulVec_mulVec,TwoStage.between_iso,Matrix.one_mulVec,testReal]
    rfl
  rw [he,piece_test _ _ _ (ref_piece S C a s _),Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => reference_le e _


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
