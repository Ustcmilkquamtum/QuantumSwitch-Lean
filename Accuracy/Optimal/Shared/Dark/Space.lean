import Accuracy.Optimal.Shared.Dark.Run
import Accuracy.Optimal.Precision.CaptureClose

/-! # Identifying a purified response with a coherent sum of comb atoms -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Dark
open Lower Lower.Frame
open Precision Precision.World

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n : ℕ} {X : Type} [Fintype X] (C : Precision.Circuit k K n)

def layout : Space C (Env k K) (Fin k) ≃ Trace C × External k K where
  toFun z := ((z.2.1,z.2.2.1),z.2.2.2,z.1)
  invFun z := (z.2.2,z.1.1,z.1.2,z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def expand (p : Trial K) :
    Operators C →ₗ[ℂ] (Space C (Env k K) (Fin k) → ℂ) where
  toFun A z := runVec A (input k p) (layout C z).1 (layout C z).2
  map_add' A B := by
    funext z
    simp only [runVec,Pi.add_apply,Matrix.add_kronecker,Matrix.add_mulVec]
  map_smul' a A := by
    funext z
    simp only [runVec,Pi.smul_apply,Matrix.smul_kronecker,Matrix.smul_mulVec,
      RingHom.id_apply]

theorem expand_run (p : Trial K) (L : Fin n → Box k K) :
    expand C p (Precision.physical C L) = run C (input k p) L := by
  funext z
  change runVec (Precision.physical C L) (input k p) (z.2.1,z.2.2.1) (z.2.2.2,z.1) = _
  rw [run,Finset.sum_apply,runVec,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.2 = z.1
  · simp [Precision.physical,atom,h,Matrix.one_apply,mul_comm]
  simp [Precision.physical,atom,h,Ne.symm h]

variable {C}

theorem emit_eq (S : Capture C X) (p : Trial K) (A : Operators C) :
    weight (S.emit p A) = weight (expand C p A) := by
  change weight (S.close fun e => runVec A (input k p) e.1 e.2) = _
  rw [S.close_weight]
  exact (weight_reindex (layout C) (fun e => runVec A (input k p) e.1 e.2)).symm

end QuantumSwitch.Accuracy.Optimal.Shared.Dark
