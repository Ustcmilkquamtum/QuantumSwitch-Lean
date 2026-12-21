import Accuracy.Optimal.Precision.Unfiltered
import Accuracy.Optimal.Precision.Squeeze

/-!
# A varying entry inserts the forward group change

The private star state, every B emission and the conjugate part of the
metric have zero Wirtinger derivative.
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
open Gaussian

namespace Prior

variable {n : ℕ} (z : ℝ)

def even (n : ℕ) := Finset.univ.filter (fun s : Fin n => s.val % 2 = 0)

theorem matrix_apply (x : Point k) (p r : Pair k) :
    matrix z x p r = (size k z : ℂ) * x (p,r) := rfl

theorem matrix_regular (p r : Pair k) : ContDiff ℝ 1 (fun x : Point k => matrix z x p r) := by
  simp only [matrix_apply]
  fun_prop

theorem matrix_forward (p r u v : Pair k) (x : Point k) :
    wir (p,r) (fun y => matrix z y u v) x = (size k z : ℂ) * unit p r u v := by
  simp only [matrix_apply]
  rw [wir_const_mul _ _ (by fun_prop),wir_apply]
  simp [unit,Matrix.single_apply,eq_comm]

theorem matrix_reverse (p r u v : Pair k) (x : Point k) :
    wir (p,r) (fun y => conj (matrix z y u v)) x = 0 := by
  simp only [matrix_apply,map_mul]
  rw [wir_const_mul _ _ (by fun_prop),wir_conj_apply,mul_zero]

theorem base_regular (i j : Record k) :
    ContDiff ℝ 1 (fun x : Point k => rawMetric (reshuffle (matrix z x)) i j) := by
  rcases i with ⟨a,p⟩
  rcases j with ⟨b,r⟩
  fin_cases a <;> fin_cases b <;> simp [rawMetric,reshuffle]
  all_goals first | exact contDiff_const | exact matrix_regular _ _ _ |
    exact Complex.conjCLE.contDiff.comp (matrix_regular _ _ _)

theorem base_forward (i j : Record k) (p r : Pair k) (x : Point k) :
    wir (p,r) (fun y => rawMetric (reshuffle (matrix z y)) i j) x =
      (size k z : ℂ) * move 0 1 (unit p r) i j := by
  rcases i with ⟨a,u⟩
  rcases j with ⟨b,v⟩
  fin_cases a <;> fin_cases b <;> simp [rawMetric,reshuffle,move,matrix_forward,matrix_reverse]

theorem component_regular (i j : Env k K) (s : Fin n) :
    ContDiff ℝ 1 (fun x : Point k => moments (matrix z x) s i j) := by
  by_cases hs : s.val % 2 = 0
  · rcases i with ⟨a,u|u⟩ <;> rcases j with ⟨b,v|v⟩ <;>
      by_cases ha : a = b <;> simp [moments,hs,effective,ha] <;>
      first | exact contDiff_const | exact base_regular _ _ _
  · simp only [moments,ite_eq_right hs]
    exact contDiff_const

theorem component_forward (i j : Env k K) (s : Fin n) (p r : Pair k) (x : Point k) :
    wir (p,r) (fun y => moments (matrix z y) s i j) x =
      if s.val % 2 = 0 then (size k z : ℂ) * relief p r i j else 0 := by
  by_cases hs : s.val % 2 = 0
  · rcases i with ⟨a,u|u⟩ <;> rcases j with ⟨b,v|v⟩ <;>
      by_cases ha : a = b <;> simp [moments,hs,effective,relief,ha,base_forward]
  · simp [moments,hs]

theorem kernel_regular (u v : Fin n → Env k K) :
    ContDiff ℝ 1 (fun x : Point k => kernel (moments (matrix z x)) u v) := by
  simp only [kernel,Matrix.of_apply]
  exact contDiff_prod (fun i _ => component_regular z (u i) (v i) i)

theorem kernel_forward (u v : Fin n → Env k K) (p r : Pair k) (x : Point k) :
    wir (p,r) (fun y => kernel (moments (matrix z y)) u v) x =
      (size k z : ℂ) * ∑ s ∈ even n, kernel (update (moments (matrix z x)) s
        (relief p r)) u v := by
  simp only [kernel,Matrix.of_apply]
  rw [wir_prod _ Finset.univ (F := fun s y => moments (matrix z y) s (u s) (v s))
    (fun s _ => (component_regular z _ _ s).differentiable (by simp) x),Finset.mul_sum,
    even,Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [component_forward]
  by_cases hs : s.val % 2 = 0
  · rw [ite_eq_left hs,ite_eq_left hs,mul_assoc]
    conv => rhs; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), update_self]
    congr 2
    exact Finset.prod_congr rfl fun t ht => by rw [update_of_ne (Finset.mem_erase.mp ht).1]
  · simp [hs]

end Prior

end QuantumSwitch.Accuracy.Optimal.Precision
