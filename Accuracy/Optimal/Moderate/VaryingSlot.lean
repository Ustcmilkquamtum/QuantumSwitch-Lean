import Accuracy.Optimal.Moderate.Directions

/-!
# First variation of an individual postponed factor

A stamped position contributes zero along every direction. At an
unoccupied position the derivative is a sum of concrete matrix units.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

open Function
variable {J : Type} [Fintype J] {neg : Bool} {i : Axis k} {S : J → Finset (Fin n)}
  {E : J → Stamp k} {a : J → ℂ} {t : Fin n}

def Varies (neg : Bool) (i : Axis k) (Y : Finset (Fin n)) (α : ℝ) (x : Draw k)
    (S : J → Finset (Fin n)) (E : J → Stamp k) (a : J → ℂ) : Prop :=
  ∀ (t : Fin n) (u v : Private k),
    direction neg i (fun y => siteMetric Y α y t u v) x =
      ∑ j, if t ∈ S j then a j * matrixUnit (E j) u v else 0

def factors (Y : Finset (Fin n)) (α : ℝ) (x : Draw k) (z : Tape k n) :=
  traceFactors (pairMetrics Y (overA α x) (overB α x)) z

def monomial (Y : Finset (Fin n)) (α : ℝ) (u v : Words n (Private k))
    (x : Draw k) (z : Tape k n) := kernel (factors Y α x z) u v

theorem factors_smooth (Y : Finset (Fin n)) (α : ℝ) (z : Tape k n)
    (t : Fin n) (u v : Private k) :
    ContDiff ℝ 1 (fun x : Draw k => factors Y α x z t u v) := by
  simp only [factors,traceFactors]
  cases z t
  · exact siteMetric_smooth Y α t u v
  · exact contDiff_const

theorem monomial_smooth (Y : Finset (Fin n)) (α : ℝ)
    (u v : Words n (Private k)) (z : Tape k n) :
    ContDiff ℝ 1 (fun x : Draw k => monomial Y α u v x z) := by
  simp only [monomial,kernel,Matrix.of_apply]
  exact contDiff_prod (f := fun t y => factors Y α y z t (u t) (v t)) (fun t _ => factors_smooth Y α z t (u t) (v t))

theorem stamp_monomial (Y : Finset (Fin n)) (α : ℝ) (u v : Words n (Private k))
    (x : Draw k) (z : Tape k n) (t : Fin n) (e : Stamp k) :
    stamp t e (monomial Y α u v x) z =
      (if z t = none then matrixUnit e (u t) (v t) else 0) *
        ∏ s ∈ Finset.univ.erase t, factors Y α x z s (u s) (v s) := by
  rw [stamp_apply]
  split
  · rw [monomial,kernel,Matrix.of_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
    congr 1
    · simp [factors,traceFactors]
    exact Finset.prod_congr rfl fun s hs => by
      simp [factors,traceFactors,update_of_ne (Finset.mem_erase.mp hs).1]
  · rw [zero_mul]

theorem Varies.at_factor (h : Varies neg i Y α x S E a)
    (z : Tape k n) (t : Fin n) (u v : Private k) :
    direction neg i (fun y => factors Y α y z t u v) x =
      ∑ j, if t ∈ S j then a j * (if z t = none then matrixUnit (E j) u v else 0) else 0 := by
  simp only [factors,traceFactors]
  cases z t
  · simp only [ite_true]
    exact h t u v
  · simp [direction_const]

theorem Varies.on_monomial (h : Varies neg i Y α x S E a)
    (u v : Words n (Private k)) (z : Tape k n) :
    direction neg i (fun y => monomial Y α u v y z) x =
      ∑ j, a j * ∑ t ∈ S j, stamp t (E j) (monomial Y α u v x) z := by
  have he : (fun y => monomial Y α u v y z) =
      fun y => ∏ t, factors Y α y z t (u t) (v t) := rfl
  rw [he,direction_prod neg i _ (A := fun t y => factors Y α y z t (u t) (v t))
    (fun t _ => (factors_smooth _ _ _ _ _ _).differentiable one_ne_zero _)]
  simp only [h.at_factor,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hJ : S j = Finset.univ.filter (fun t => t ∈ S j) := by ext t; simp
  conv => rhs; rw [hJ,Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [stamp_monomial]
  split <;> simp [mul_assoc]


end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
