import Accuracy.Optimal.Precision.ActualMark

/-!
# The same-slot U and B cancellation survives the helper process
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

abbrev darkTrace (l m : Pair k) :=
  S.traceB C a c e s l m (boxB F) (dB (World.B K) F c e m)

theorem trace_cancel :
    (k:ℂ)⁻¹ • (∑ m, S.darkTrace C a F c e s l m) =
      (((S.staged C a).deck.gate s).relay
        (mixed (boxB F) (dB (U K) F c e l))) ⊗ₖ
        (1 : CMatrix ((S.staged C a).tapes.mid s)) := by
  ext ⟨x,n⟩ ⟨y,j⟩
  have hi (m : Pair k) := S.traceB_entry C a c e s l m (boxB F) (dB (World.B K) F c e m) x y n j
  simp only [Matrix.smul_apply,Matrix.sum_apply,darkTrace,hi,
    Matrix.kroneckerMap_apply,Matrix.one_apply]
  by_cases h : n = j
  · simp only [h,ite_true,mul_one]
    rw [← Matrix.sum_apply,← Matrix.smul_apply,← map_sum,← map_smul,
      World.cancel_B _ _ _ _ _ (S.by_trace C a s j)]
  · simp [h]

def localDark :=
  (S.staged C a).liveControl
    ((S.staged C a).rightOp (S.remembered C a) c e s l m 1) s.succ *
    (S.staged C a).second (dB (World.B K) F c e m) s

def localDiff :=
  (S.staged C a).second (dB (U K) F c e l) s -
    (k:ℂ)⁻¹ • ∑ m, S.localDark C a F c e s l m

theorem localDark_pull :
    ((S.staged C a).second (boxB F) s)ᴴ * S.localDark C a F c e s l m =
      (1 : CMatrix (Transcript k (s.val+1) s.val)) ⊗ₖ S.darkTrace C a F c e s l m := by
  rw [localDark,← Matrix.mul_assoc,right_cross,referee,Matrix.one_kronecker_one,
    Matrix.one_kronecker_one]

theorem localDiff_pull :
    ((S.staged C a).second (boxB F) s)ᴴ * S.localDiff C a F c e s l = 0 := by
  rw [localDiff,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_sum,sub_eq_zero,gramB]
  erw [Finset.sum_congr rfl (fun m (_ : m ∈ (Finset.univ : Finset (Pair k))) =>
    S.localDark_pull C a F c e s l m)]
  let T := Transcript k (s.val+1) s.val
  have hh := congrArg (fun D => (1 : CMatrix T) ⊗ₖ D) (S.trace_cancel C a F c e s l)
  refine Eq.trans hh.symm ?_
  ext x y
  simp only [Matrix.kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
