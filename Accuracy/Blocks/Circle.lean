import Accuracy.Blocks.Moment
import Accuracy.Blocks.Transition

/-!
# Mean-square monotonicity on circles

The measure is Haar probability on the unit circle. Its power
orthogonality gives the exact coefficient identity, including coincident
degrees, before comparison of the two radii.
-/

open Matrix QIT MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks

variable {q : ℕ} {f : ℂ → ℂ}

theorem char_moment (i j : ℕ) (a b : ℂ) :
    (∫ z : Circle, a * (z : ℂ)^i * conj (b * (z : ℂ)^j) ∂circleLaw) =
      if i = j then a * conj b else 0 := by
  have he (z : Circle) : a * (z : ℂ)^i * conj (b * (z : ℂ)^j) =
      a * conj b * ((z : ℂ)^i * conj ((z : ℂ)^j)) := by rw [map_mul]; ring
  simp only [he,integral_const_mul,power_orthogonal,mul_ite,mul_one,mul_zero]

theorem circle_square (a : Fin (q+1) → ℂ) :
    (∫ z : Circle, ‖∑ i, a i * (z : ℂ)^(i : ℕ)‖^2 ∂circleLaw) = ∑ i, ‖a i‖^2 := by
  have hi (i j : Fin (q+1)) :
      Integrable (fun z : Circle => a i * (z : ℂ)^(i : ℕ) *
        conj (a j * (z : ℂ)^(j : ℕ))) circleLaw := by
    have hz : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  have he (x : ℂ) : ((‖x‖^2 : ℝ) : ℂ) = x * conj x := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [he,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi j i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi j i)]
  simp only [char_moment]
  rw [Finset.sum_eq_single i]
  · exact ite_eq_left rfl
  · exact fun j _ hj => ite_eq_right (fun e => hj (Fin.ext e))
  · simp

theorem Degree.mean (h : Degree q f) (r : ℝ) :
    ∃ a : Fin (q+1) → ℂ,
      (∫ z : Circle, ‖f (r * (z : ℂ))‖^2 ∂circleLaw) =
          ∑ i, ‖a i‖^2 * (|r|^(i : ℕ))^2 ∧
      (∫ z : Circle, ‖f (z : ℂ)‖^2 ∂circleLaw) = ∑ i, ‖a i‖^2 := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_,?_⟩
  · simp only [ha,mul_pow,← mul_assoc]
    rw [circle_square (fun i => a i * (r : ℂ)^(i : ℕ))]
    simp [norm_pow,mul_pow]
  · simp only [ha,circle_square]

theorem Degree.continuous (h : Degree q f) : Continuous f := by
  obtain ⟨a,ha⟩ := h
  rw [funext ha]
  fun_prop

theorem Degree.integrable (h : Degree q f) (r : ℝ) :
    Integrable (fun z : Circle => ‖f (r * (z : ℂ))‖^2) circleLaw := by
  have hz : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have hf := h.continuous
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

theorem Degree.radial (h : Degree q f) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∫ z : Circle, ‖f (r * (z : ℂ))‖^2 ∂circleLaw) ≤
      ∫ z : Circle, ‖f (z : ℂ)‖^2 ∂circleLaw := by
  obtain ⟨a,ha,hb⟩ := h.mean r
  rw [ha,hb,abs_of_nonneg hr]
  exact Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (by positivity) (pow_le_one₀ hr hr'))

end QuantumSwitch.Accuracy.Blocks
