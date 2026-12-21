import Accuracy.Optimal.Moderate.Amount

/-! # Each differentiation inserts the indicated raw matrix units -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

variable [NeZero k]

theorem metricV (α : ℝ) (x : Draw k) (m : Pair k) (u v : Private k) :
    δ (fun y => metricFor 0 α y u v) x (1,m) =
      ∑ l, ((α:ℂ) * coord x 0 l) * matrixUnit (plusA.entry l m) u v := by
  rw [metric_pos]
  simp [δ_amount,δbar_amount,mul_ite,face_zero]
  rw [face_fixed_col]
  rfl

theorem metricW (α : ℝ) (x : Draw k) (m : Pair k) (u v : Private k) :
    δ (fun y => metricFor 1 α y u v) x (2,m) =
      ∑ l, ((α:ℂ) * conj (coord x 0 l)) * matrixUnit (plusB.entry m l) u v := by
  rw [metric_pos]
  simp [δ_amount,δbar_amount,mul_ite,face_zero]
  rw [face_fixed_row]
  rfl

theorem metricWbar (α : ℝ) (x : Draw k) (m : Pair k) (u v : Private k) :
    δbar (fun y => metricFor 1 α y u v) x (2,m) =
      ∑ l, ((α:ℂ) * coord x 0 l) * matrixUnit (minusB.entry l m) u v := by
  rw [metric_neg]
  simp [δ_amount,δbar_amount,mul_ite,apply_ite (conj : ℂ → ℂ),face_zero]
  rw [face_fixed_row]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [unit_swap]
  rfl

theorem metricUbarA (α : ℝ) (x : Draw k) (m : Pair k) (u v : Private k) :
    δbar (fun y => metricFor 0 α y u v) x (0,m) =
      ∑ l, ((α:ℂ) * conj (coord x 1 l)) * matrixUnit (minusA.entry l m) u v := by
  rw [metric_neg]
  simp [δ_amount,δbar_amount,mul_ite,apply_ite (conj : ℂ → ℂ),face_zero]
  rw [face_fixed_row]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [unit_swap]
  rfl

theorem metricUbarB (α : ℝ) (x : Draw k) (m : Pair k) (u v : Private k) :
    δbar (fun y => metricFor 1 α y u v) x (0,m) =
      ∑ l, ((α:ℂ) * coord x 2 l) * matrixUnit (plusB.entry l m) u v := by
  rw [metric_neg]
  simp [δ_amount,δbar_amount,mul_ite,face_zero]
  rw [face_fixed_col]
  rfl


end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
