import Accuracy.Optimal.Moderate.MetricFaces

/-! # The four scalar product rules for the two correlated overlaps -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

theorem coord_diff (j : Fin 3) (m : Pair k) (x : Draw k) :
    DifferentiableAt ℝ (fun y => coord y j m) x := (coord_smooth _ _).differentiable one_ne_zero _

variable [NeZero k]

theorem δ_amount (i : Axis k) (d : Bit) (α : ℝ) (r j : Pair k) (x : Draw k) :
    δ (fun y => amount d α y r j) x i =
    if d = 0 then
      (α:ℂ) * ((if (0,r) = i then coord x 1 j else 0) +
        (if (1,j) = i then coord x 0 r else 0))
    else (α:ℂ) * (if (2,r) = i then conj (coord x 0 j) else 0) := by
  by_cases hd : d = 0
  · simp only [amount,ite_eq_left hd]
    rw [δ_const_mul (F := fun y => coord y 0 r * coord y 1 j) _ _ ((coord_diff 0 r x).mul (coord_diff 1 j x)),
      δ_mul _ (coord_diff 0 r x) (coord_diff 1 j x)]
    simp [ite_mul,mul_ite]
  · simp only [amount,ite_eq_right hd]
    rw [δ_const_mul (F := fun y => conj (coord y 0 j) * coord y 2 r) _ _ ((conj_diff (coord_diff 0 j x)).mul (coord_diff 2 r x)),
      δ_mul _ (conj_diff (coord_diff 0 j x)) (coord_diff 2 r x)]
    simp [mul_ite]

theorem δbar_amount (i : Axis k) (d : Bit) (α : ℝ) (r j : Pair k) (x : Draw k) :
    δbar (fun y => amount d α y r j) x i =
    if d = 0 then 0 else (α:ℂ) * (if (0,j) = i then coord x 2 r else 0) := by
  by_cases hd : d = 0
  · simp only [amount,ite_eq_left hd]
    rw [δbar_const_mul (F := fun y => coord y 0 r * coord y 1 j) _ _ ((coord_diff 0 r x).mul (coord_diff 1 j x)),
      δbar_mul _ (coord_diff 0 r x) (coord_diff 1 j x)]
    simp
  · simp only [amount,ite_eq_right hd]
    rw [δbar_const_mul (F := fun y => conj (coord y 0 j) * coord y 2 r) _ _ ((conj_diff (coord_diff 0 j x)).mul (coord_diff 2 r x)),
      δbar_mul _ (conj_diff (coord_diff 0 j x)) (coord_diff 2 r x)]
    simp [ite_mul]

omit [NeZero k] in
theorem metric_pos (i : Axis k) (d : Bit) (α : ℝ) (x : Draw k) (u v : Private k) :
    δ (fun y => metricFor d α y u v) x i =
      faceValue d (fun r j => δ (fun y => amount d α y r j) x i) u v +
      faceValue d (fun r j => conj (δbar (fun y => amount d α y r j) x i)) v u := by
  simpa only [direction, Bool.false_eq_true,ite_false,δ_conj]
    using direction_metric false i d α x u v

omit [NeZero k] in
theorem metric_neg (i : Axis k) (d : Bit) (α : ℝ) (x : Draw k) (u v : Private k) :
    δbar (fun y => metricFor d α y u v) x i =
      faceValue d (fun r j => δbar (fun y => amount d α y r j) x i) u v +
      faceValue d (fun r j => conj (δ (fun y => amount d α y r j) x i)) v u := by
  simpa only [direction,ite_true,δbar_conj]
    using direction_metric true i d α x u v


end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
