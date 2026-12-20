import QuantumSwitch.Gaussian.Count
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Trace words for Gaussian matrices with operator coefficients -/

open Finset Equiv Matrix MeasureTheory QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
noncomputable section
namespace QuantumSwitch.Gaussian

theorem word_pow_sum {M I : Type} [Semiring M] [Fintype I] (f : I → M) (p : ℕ) :
    (∑ i, f i)^p = ∑ z : Fin p → I, (List.ofFn (fun t => f (z t))).prod := by
  classical
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ',ih,Finset.sum_mul,
      ← (Fin.consEquiv (fun _ : Fin (p+1) => I)).sum_comp,Fintype.sum_prod_type]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,List.ofFn_succ,List.prod_cons,
      Fin.cons_zero,Fin.cons_succ,Finset.mul_sum]

variable {L K R : Type} [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]
    [Fintype R] {p : ℕ}

theorem tensor_prod (A : Fin p → Matrix L L ℂ) (B : Fin p → Matrix K K ℂ) :
    (List.ofFn (fun t => A t ⊗ₖ B t)).prod =
      (List.ofFn A).prod ⊗ₖ (List.ofFn B).prod := by
  induction p with
  | zero => simp
  | succ p ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    rw [ih (fun i => A i.succ) (fun i => B i.succ),← mul_kronecker_mul]

def pack (A : R → Matrix L L ℂ) (B : R → Matrix K K ℂ) := ∑ i, A i ⊗ₖ B i

def pairWord (A : R → Matrix L L ℂ) (i j : Fin p → R) : ℂ :=
  (List.ofFn (fun t => (A (i t))ᴴ * A (j t))).prod.trace

theorem pack_trace (A : R → Matrix L L ℂ) (B : R → Matrix K K ℂ) (p : ℕ) :
    (((pack A B)ᴴ * pack A B)^p).trace =
      ∑ i : Fin p → R, ∑ j, pairWord A i j * pairWord B i j := by
  have h : (pack A B)ᴴ * pack A B =
      ∑ z : R × R, ((A z.1)ᴴ * A z.2) ⊗ₖ ((B z.1)ᴴ * B z.2) := by
    simp only [pack,conjTranspose_sum,Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type,
      conjTranspose_kronecker,← mul_kronecker_mul]
    exact sum_comm
  rw [h,word_pow_sum,Matrix.trace_sum,split_sum]
  simp only [tensor_prod,trace_kronecker,pairWord]

end QuantumSwitch.Gaussian
