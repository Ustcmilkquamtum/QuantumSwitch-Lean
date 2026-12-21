import Accuracy.Optimal.Moderate.IdealMean

/-! # Signed differentiation on the normalized coordinates -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

variable {F G : Draw k → ℂ} {J : Type}

def direction (neg : Bool) (i : Axis k) (F : Draw k → ℂ) (x : Draw k) :=
  if neg then δbar F x i else δ F x i

theorem direction_const (neg : Bool) (i : Axis k) (z : ℂ) :
    direction neg i (fun _ => z) x = 0 := by
  cases neg <;> simp [direction]

theorem direction_const_mul (neg : Bool) (i : Axis k) (z : ℂ)
    (hf : DifferentiableAt ℝ F x) :
    direction neg i (fun y => z * F y) x = z * direction neg i F x := by
  cases neg
  · exact δ_const_mul _ _ hf
  · exact δbar_const_mul _ _ hf

theorem direction_sum (neg : Bool) (i : Axis k) (s : Finset J) {A : J → Draw k → ℂ}
    (h : ∀ j ∈ s, DifferentiableAt ℝ (A j) x) :
    direction neg i (fun y => ∑ j ∈ s, A j y) x = ∑ j ∈ s, direction neg i (A j) x := by
  cases neg
  · exact δ_sum _ _ h
  · exact δbar_sum _ _ h

theorem direction_prod [DecidableEq J] (neg : Bool) (i : Axis k) (s : Finset J)
    {A : J → Draw k → ℂ} (h : ∀ j ∈ s, DifferentiableAt ℝ (A j) x) :
    direction neg i (fun y => ∏ j ∈ s, A j y) x =
      ∑ j ∈ s, direction neg i (A j) x * ∏ t ∈ s.erase j, A t x := by
  cases neg
  · exact δ_prod _ _ h
  · exact δbar_prod _ _ h

theorem direction_linear [Fintype J] (neg : Bool) (i : Axis k)
    (P : (J → ℂ) →ₗ[ℂ] ℂ) {F : Draw k → J → ℂ}
    (h : ∀ j, DifferentiableAt ℝ (fun y => F y j) x) :
    direction neg i (fun y => P (F y)) x =
      P (fun j => direction neg i (fun y => F y j) x) := by
  classical
  have he (v : J → ℂ) : P v = ∑ j, P (Pi.single j 1) * v j := by
    have ht : v = ∑ j, v j • Pi.single j 1 := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    conv => lhs; rw [ht,map_sum]
    simp [mul_comm]
  have hh : (fun y => P (F y)) = fun y => ∑ j, P (Pi.single j 1) * F y j := funext fun y => he _
  rw [hh,he (fun j => direction neg i (fun y => F y j) x)]
  rw [direction_sum _ _ _ (A := fun j y => P (Pi.single j 1) * F y j)
    (fun j _ => (h j).const_mul _)]
  exact Finset.sum_congr rfl fun j _ => direction_const_mul _ _ _ (h j)

def siteMetric (Y : Finset (Fin n)) (α : ℝ) (x : Draw k) (t : Fin n) :=
  metric (pairMetrics Y (overA α x) (overB α x) t)

theorem siteMetric_smooth (Y : Finset (Fin n)) (α : ℝ) (t : Fin n) (u v : Private k) :
    ContDiff ℝ 1 (fun x : Draw k => siteMetric Y α x t u v) := by
  rcases u with (⟨i,a⟩|u) <;> rcases v with (⟨j,b⟩|v)
  · simp only [siteMetric,metric,Matrix.fromBlocks_apply₁₁,rawMetric,Matrix.of_apply,pairMetrics]
    by_cases h : i = j
    · simp only [ite_eq_left h]; exact contDiff_const
    simp only [ite_eq_right h]
    by_cases ht : t ∈ Y <;> by_cases hi : i = 0 <;>
      simp only [ht,hi,ite_true,ite_false,overA,overB,Matrix.of_apply] <;>
      first
      | exact contDiff_const.mul ((coord_smooth _ _).mul (conj_smooth (coord_smooth _ _)))
      | exact contDiff_const.mul ((coord_smooth _ _).mul (coord_smooth _ _))
      | exact conj_smooth (contDiff_const.mul ((coord_smooth _ _).mul (conj_smooth (coord_smooth _ _))))
      | exact conj_smooth (contDiff_const.mul ((coord_smooth _ _).mul (coord_smooth _ _)))
  all_goals simp only [siteMetric,metric,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂]; exact contDiff_const


end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
