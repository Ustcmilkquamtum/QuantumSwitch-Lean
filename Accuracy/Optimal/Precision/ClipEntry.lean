import Accuracy.Optimal.Precision.MaskClip

/-!
# The two-sided X matrix at the last A insertion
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

open Moments Shared

theorem expose_sub (D E : CMatrix (Record k)) :
    expose D - expose E = expose (D-E) := by
  ext (i|i) (j|j) <;> simp [expose]

theorem expose_compress (P D : CMatrix (Record k)) :
    (1 - expose (1-P)) * expose D * (1 - expose (1-P)) =
      expose (P * D * P) := by
  rw [Matrix.sub_mul,Matrix.one_mul,expose_mul,expose_sub,Matrix.sub_mul,
    Matrix.one_mul,sub_sub_cancel,Matrix.mul_sub,Matrix.mul_one,
    expose_mul,expose_sub,Matrix.mul_sub,Matrix.mul_one,sub_sub_cancel]

theorem clip_unit (D : Bank k K) (a : Tag K) (B : ℝ) (c e : Bit) (l m : Pair k) :
    (1 - rejected a D) * aUnit K B c e l m * (1 - rejected a D) =
      aProbe K B c e
        ((D.Px (angle a c) * columnUnit l * D.Px (angle a e)) ⊗ₖ columnUnit m) := by
  rw [rejected,aUnit,twin_unit,aProbe,aProbe,expose_compress,Matrix.mul_smul,
    Matrix.smul_mul,projX,groups_move,move_groups,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

theorem clipAt_eq (n : (S.staged C a).tapes.End) :
    S.clipAt C a s (aUnit K S.B c e l m) n =
      aProbe K S.B c e
        ((((S.priorBank C a n s).Px (angle a c) * columnUnit l *
          (S.priorBank C a n s).Px (angle a e))) ⊗ₖ columnUnit m) :=
  clip_unit _ _ _ _ _ _ _

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
