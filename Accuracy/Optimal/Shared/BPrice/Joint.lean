import Accuracy.Optimal.Shared.BPrice.Positive

/-! # The local two-stage estimate in terms of two arbitrary positive forms -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

variable {X : Type} [Fintype X]

def tariff (k : ℕ) : ℝ := 1 / (6 * k)

variable (Q : CMatrix (Fin k)) (U V : Fin k → Fin k → CMatrix X)

def joint (p r : Pair k) :=
  tariff k • ((2:ℝ) • reversed U p r + product Q V p r)

def marginalX (y z : Fin k) :=
  tariff k • ((2:ℝ) • traceLine 1 U y z + Q.trace.re • V y z)

def marginalY (i j : Fin k) :=
  tariff k • ((2*(k:ℝ)) • U i j + traceLine Q V i j)

variable [NeZero k] (hQ : IsStarProjection Q) (ht : (k:ℝ)/2 ≤ Q.trace.re)
   (hU : nonneg U) (hV : nonneg V)

omit [NeZero k] in
include ht hU hV in
theorem marginalX_lower (v : Fin k → X → ℂ) :
    ((k:ℝ)/2)*testLine V v ≤ 2*testLine (traceLine 1 U) v + Q.trace.re*testLine V v :=
  le_add_of_nonneg_of_le (mul_nonneg (by norm_num)
    (traceLine_nonneg (IsStarProjection.one _) hU v))
      (mul_le_mul_of_nonneg_right ht (hV v))

include ht hU hV in
theorem entry_lower (v : Fin k → X → ℂ) :
    testLine V v ≤ 12 * testLine (marginalX Q U V) v := by
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hc : 0 ≤ tariff k := by unfold tariff; positivity
  unfold marginalX
  rw [testLine_scale,testLine_add,testLine_scale,testLine_scale,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (marginalX_lower Q U V ht hU hV v)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 12) hc))
  exact le_of_eq (by unfold tariff; field_simp; ring)

include hQ ht hU hV in
theorem joint_bound (f : Pair k → X → ℂ) :
    grid (joint Q U V) f ≤ 2 / (k:ℝ) *
      ((∑ j, testLine (marginalX Q U V) (fun y => f (y,j))) +
        ∑ y, testLine (marginalY Q U V) (fun j => f (y,j))) := by
  have ht' : 0 ≤ tariff k := by unfold tariff; positivity
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  have hx (j : Fin k) :
      tariff k * testLine V (fun y => f (y,j)) ≤
        2 / (k:ℝ) * testLine (marginalX Q U V) (fun y => f (y,j)) := by
    unfold marginalX
    rw [testLine_scale,testLine_add,testLine_scale,testLine_scale,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (marginalX_lower Q U V ht hU hV _)
      (mul_nonneg (by positivity : (0:ℝ) ≤ 2/k) ht'))
    exact le_of_eq (by field_simp)
  have hy (y : Fin k) :
      tariff k * (2 * testLine U (fun j => f (y,j))) ≤
        2 / (k:ℝ) * testLine (marginalY Q U V) (fun j => f (y,j)) := by
    unfold marginalY
    rw [testLine_scale,testLine_add,testLine_scale,← mul_assoc (2 / (k:ℝ))]
    have h' := traceLine_nonneg hQ hV (fun j => f (y,j))
    have hv := hU (fun j => f (y,j))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right h') (mul_nonneg (by positivity : (0:ℝ) ≤ 2/k) ht'))
    have hmul (z : ℝ) : 2 / (k:ℝ) * tariff k * (2 * k * z) = tariff k * (4*z) := by
      field_simp
      ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (by linarith) ht'
  unfold joint
  rw [grid_scale,grid_add,grid_scale,reversed_grid,mul_add,mul_add (2 / (k:ℝ)),add_comm]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (product_le Q V f hQ hV) ht').trans ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hx j
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => hy y

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
