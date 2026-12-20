import Accuracy.Score.Wirtinger.Parts
import Accuracy.Score.Wirtinger.Normalization

/-!
# Normalized functional for sums of private records

A fixed orthogonal sum has a fixed finite index set, including zero
columns. The same density is used for all branches.
-/

open Matrix QIT QuantumSwitch.Gaussian MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {A : Type} {m q : A → ℕ} (u : Cutoff I) (H : ∀ j, Branch I (m j) (q j)) (s : Finset A)
  {p : ℝ} {x : Raw I}

def integrand (p : ℝ) (x : Raw I) : ℂ :=
  ∑ j ∈ s, ∫ U, J (raw (H j)) (point p x U) ∂unitaryHaarMeasure

def functional (p : ℝ) : ℂ :=
  (∫ x, u.g x * integrand H s p x ∂standard (I × I)) / (Z u : ℂ)

theorem family_parts (hp : 0 < p) (hq : p ≤ 1/4) :
    MeanIdentity (standard (I × I))
      (fun x => u.g x * integrand H s p x)
      (fun x => u.g x * (S u p x * response H s p x).trace) := by
  have ht := fun j (_ : j ∈ s) => (branch_parts u (H j) hp hq).left
  have hs := fun j (_ : j ∈ s) => (branch_parts u (H j) hp hq).right
  simp only [integrand, response, Matrix.trace_sum, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ ht, integrable_finsetSum _ hs, ?_⟩
  rw [integral_finsetSum _ ht, integral_finsetSum _ hs]
  exact Finset.sum_congr rfl fun j _ => (branch_parts u (H j) hp hq).eq

theorem family_score (hp : 0 < p) (hq : p ≤ 1/4) (hx : ‖scaled x‖ ≤ 1/2) :
    score (fun y => center (response H s p y)) x = -(p/2) * (integrand H s p x).re := by
  simp only [response, center_finset]
  rw [score_sum (s := s) (f := fun j y => center (meanResponse (H j) p y))
    (fun j _ => meanResponse_smooth (H j) p)]
  have hk := seed_unit hp hq hx
  simp only [integrand, Complex.re_sum, Finset.mul_sum, physical_score _ (seed_gram hp hq hx) hk,
    raw_J _ hk, point]

theorem unscaled_eq (p : ℝ) :
    functional u H s p * (Z u : ℂ) = ∫ x, u.g x * integrand H s p x ∂standard (I × I) := by
  rw [functional, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Z_pos u).ne')]

theorem average_ideal (hp : 0 < p) (hq : p ≤ 1/4) :
    (∫ x, u.g x * ∫ U, J ideal (point p x U) ∂unitaryHaarMeasure ∂standard (I × I)) /
      (Z u : ℂ) = -(1 - 1 / (Fintype.card I : ℂ)^2) := by
  have he : (fun x => u.g x * ∫ U, J ideal (point p x U) ∂unitaryHaarMeasure) =
      (fun x => u.g x * -(1 - 1 / (Fintype.card I : ℂ)^2)) := by
    funext x
    by_cases hx : x ∈ tsupport u.g
    · simp only [ideal_J (point_unit u hp hq hx _), integral_const, probReal_univ, one_smul]
    have hz : u.g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    rw [hz, zero_mul, zero_mul]
  rw [he, integral_mul_const, Z_integral, mul_div_cancel_left₀ _
    (Complex.ofReal_ne_zero.mpr (Z_pos u).ne')]

end QuantumSwitch.Accuracy.Score.Wirtinger
