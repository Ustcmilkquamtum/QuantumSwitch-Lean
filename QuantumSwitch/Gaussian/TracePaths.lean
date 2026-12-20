import QuantumSwitch.Gaussian.Wick
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin

/-! # Matrix words as sums over closed index paths -/

open Matrix Finset
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K : Type} [Fintype K] [DecidableEq K]

theorem word_entry {n : ℕ} (A : Fin (n+1) → Matrix K K ℂ) (i j : K) :
    (List.ofFn A).prod i j = ∑ x : Fin n → K, ∏ t : Fin (n+1),
      A t (@Fin.cons n (fun _ => K) i x t) (@Fin.snoc n (fun _ => K) x j t) := by
  induction n generalizing i with
  | zero =>
    simp [List.ofFn_succ,Fin.snoc_eq_cons_rotate]
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,Matrix.mul_apply,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => K)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [ih,Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,← Fin.cons_snoc_eq_snoc_cons,
      Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem word_trace {n : ℕ} (hn : 0 < n) (A : Fin n → Matrix K K ℂ) :
    (List.ofFn A).prod.trace = ∑ x : Fin n → K, ∏ t, A t (x t) (x (finRotate n t)) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [trace,← (Fin.consEquiv (fun _ : Fin (n+1) => K)).sum_comp,Fintype.sum_prod_type]
    simp only [diag_apply,word_entry,Fin.snoc_eq_cons_rotate,Fin.consEquiv,Equiv.coe_fn_mk]

theorem power_trace (A : Matrix K K ℂ) {n : ℕ} (hn : 0 < n) :
    (A^n).trace = ∑ x : Fin n → K, ∏ t, A (x t) (x (finRotate n t)) := by
  simpa using word_trace hn (fun _ => A)

end QuantumSwitch.Gaussian
