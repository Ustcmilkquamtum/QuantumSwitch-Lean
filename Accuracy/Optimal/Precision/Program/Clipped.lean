import Accuracy.Optimal.Precision.Program.Move

/-! # Pulling a clipped A mark back to its own chronological cut -/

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

variable (l m : Pair k)

def readX : ControlAt S C a s :=
  (S.beforeA a s).map fun D => aProbe K S.B c e
    ((D.Px (angle a c) * columnUnit l * D.Px (angle a e)) ⊗ₖ columnUnit m)

theorem clip_event (Z : CMatrix (Fin k)) :
    S.clipped C a c e s l m Z = event S C a s (readX S C a s c e l m) Z := by
  simp only [Setting.clipped,Setting.clippedTape,Setting.clipAt_eq]
  rfl

def localClip : CMatrix ((S.staged C a).mid s) :=
  (k:ℂ)⁻¹ • ∑ m, localEvent S C a s (readX S C a s c e l m) (columnUnit m)

theorem clip_move (v : (S.staged C a).mid s → ℂ) :
    S.rowClip C a c e s l *ᵥ ((S.law C a F).between s *ᵥ v) =
      (S.law C a F).between s *ᵥ (localClip S C a s c e l *ᵥ v) := by
  let D : Matrix (S.Evidence C a) ((S.staged C a).mid s) ℂ := (S.law C a F).between s
  change _ = D *ᵥ (localClip S C a s c e l *ᵥ v)
  simp only [Setting.rowClip,clip_event,localClip,Matrix.smul_mulVec,Matrix.mulVec_smul,
    Matrix.sum_mulVec,Matrix.mulVec_sum,carry]
  rfl

theorem clip_piece (v : (S.staged C a).mid s → ℂ) (z : IndexAt S C a s) :
    piece (localClip S C a s c e l *ᵥ v) z =
      fee K S.B • (insert k c *ᵥ (filtered S C a s c e z l *ᵥ extracted S C a s z e v)) := by
  let D := filtered S C a s c e z l
  have h : piece (localClip S C a s c e l *ᵥ v) z =
      ((k:ℂ)⁻¹ • ∑ m, columnUnit m ⊗ₖ aProbe K S.B c e (D ⊗ₖ columnUnit m)) *ᵥ piece v z := by
    simp only [localClip,Matrix.smul_mulVec,Matrix.sum_mulVec]
    funext j
    simp only [piece,Pi.smul_apply,Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => congrFun
      (split_event S C a s (readX S C a s c e l m) (columnUnit m) v z) j
  rw [h,clip_matrix,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  rfl

def localFirst : (S.staged C a).mid s → ℂ :=
  (k:ℂ)⁻¹ • ∑ l, localClip S C a s c e l *ᵥ changeAt S C a F p s c e l

theorem first_move :
    S.firstClipped C a F c e (S.state C a F p) s =
      (S.law C a F).between s *ᵥ localFirst S C a F p s c e := by
  let D : Matrix (S.Evidence C a) ((S.staged C a).mid s) ℂ := (S.law C a F).between s
  change _ = D *ᵥ localFirst S C a F p s c e
  simp only [Setting.firstClipped,localFirst,change_output,clip_move,
    Matrix.mulVec_smul,Matrix.mulVec_sum]
  rfl

theorem first_piece (z : IndexAt S C a s) :
    piece (localFirst S C a F p s c e) z =
      (k:ℂ)⁻¹ • fee K S.B • (insert k c *ᵥ changedRow S C a F p s c e z) := by
  simp only [localFirst,changedRow,Matrix.mulVec_sum,Finset.smul_sum]
  funext j
  simp only [piece,Finset.sum_apply,Pi.smul_apply]
  exact Finset.sum_congr rfl fun l _ => congrArg ((k:ℂ)⁻¹ • ·)
    (congrFun (clip_piece S C a s c e l (changeAt S C a F p s c e l) z) j)

theorem first_weight :
    weight (S.firstClipped C a F c e (S.state C a F p) s) =
      (k:ℝ)⁻¹^2 * (‖fee K S.B‖^2 * ∑ z, weight (changedRow S C a F p s c e z)) := by
  erw [first_move,iso_weight (TwoStage.between_iso _ _),piece_weight]
  simp only [first_piece,weight_scale,iso_weight (insert_iso c),norm_inv,
    Complex.norm_natCast,Finset.mul_sum]


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
