import Accuracy.Optimal.Precision.BCore

/-!
# B cancellation at arbitrary input, including the reset complement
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

variable [NeZero k] [NeZero K]

def resetLaw : CMatrix (Code k K) →ₗ[ℂ] CMatrix (Port k K) where
  toFun A := ∑ f, (retract f)ᴴ * A * retract f
  map_add' _ _ := by simp [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

def screenRecord (D : CMatrix (Record k)) : Box k K →ₗ[ℂ] Box k K where
  toFun := changeRecord (T := Device k K) (effective D)
  map_add' X Y := by funext i; simp [changeRecord,smul_add,Finset.sum_add_distrib]
  map_smul' a X := by
    funext i
    simp only [changeRecord,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem mixed_B (F : Frames k K) (A : Active k K) :
    mixed (boxB F) (install A 1) = resetLaw (pull (coreB F) A) := by
  change innerStep (T := Device k K) (install (coreB F) 1) _ = _
  rw [install_pull,Matrix.conjTranspose_one]
  simp only [Matrix.one_mul,Matrix.mul_one]
  rfl

theorem screen_install (A : Active k K) (D : CMatrix (Record k)) :
    screenRecord D (install A 1) = install (alter D A) 1 := alter_install _ _ _

theorem bProbe_blind (F : Frames k K) (Q : CMatrix (Fin k)) {c d : Bit} (h : c ≠ d)
    (l m : Pair k) :
    mixed (boxB F) (screenRecord (bearing Q c d l m) (boxB F)) = 0 := by
  rw [bearing,← move_scale]
  exact transfer_B_zero F h _

namespace World

variable (F : Frames k K) (Q : CMatrix (Fin k)) (c d : Bit) (l m : Pair k)

theorem cancel_B (ht : Q.trace ≠ 0) :
    (k:ℂ)⁻¹ • (∑ m, mixed (boxB F)
        (screenRecord (bearing Q c d l m) (dB (B K) F c d m))) =
      mixed (boxB F) (dB (U K) F c d l) := by
  simp only [dB,screen_install,mixed_B,← map_sum,← map_smul,cancel_core F Q c d l ht]

def firstStage (Q : CMatrix (Fin k)) (c d : Bit) (m : Pair k) (a : Tag K) :
    CMatrix (Port k K) :=
  resetLaw (boost 0 c d (fun b => if b = a then Q * columnUnit m * Q else 0))

theorem pull_T (a : Tag K) (p : Pair k) :
    mixed (boxB F) (screenRecord (bearing Q c d l m) (dB (T a) F c d p)) =
      ((k:ℂ)⁻¹ * traceRatio Q * columnUnit l p.1 p.2) • firstStage Q c d m a := by
  rw [dB,screen_install,mixed_B,bearing_T,map_smul]
  rfl

theorem pull_fixedB (G : Geometry k) (O : Angles k K) (p : Pair k) :
    mixed (boxB F) (screenRecord (bearing Q c d l m) (fixedB G O F c d p)) =
      ∑ a, (energy G O c d p a l.1 l.2 * (k:ℂ)⁻¹ * traceRatio Q) •
        firstStage Q c d m a := by
  rw [fixedB,dB_A,zero_add,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_sum,map_smul,pull_T,smul_smul]
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · rw [column_here,mul_one,← mul_assoc]
  · intro r _ hn
    simp [columnUnit,unitEntry,Ne.symm hn]

end World

end QuantumSwitch.Accuracy.Optimal.Precision
