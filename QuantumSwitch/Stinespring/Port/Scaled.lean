import QuantumSwitch.Stinespring.Port.Factors
import QuantumSwitch.Stinespring.Port.Sine.Average
import QuantumSwitch.Young.Neighbours

/-!
# Normalization of central filters

The same normalization is used on the full bank (scale 1) and after
last-port compression (scale d m). The trace sees only supported diagrams.
Zero weights never require a nonzero denominator.
-/

namespace QuantumSwitch.Port

open QIT Matrix Young Real
open scoped Classical

noncomputable section

variable {d n : ℕ} {μ ν : YoungDiagram} {w : YoungDiagram → ℝ}

theorem parent_height (h : Branch μ ν) (hν : ν.colLen 0 ≤ d) : μ.colLen 0 ≤ d := by
  obtain ⟨⟨i,j⟩, hp⟩ := h
  rw [hp.height] at hν
  exact le_trans (le_max_left _ _) hν

theorem children_height (hw : ∀ ν, w ν ≠ 0 → ν.colLen 0 ≤ d)
    (h : Sine.children n w μ ≠ 0) : μ.colLen 0 ≤ d := by
  by_contra hn
  apply h
  refine Finset.sum_eq_zero fun ν _ => ?_
  split
  · rename_i hb
    exact by_contra fun hw' => hn (parent_height hb (hw ν hw'))
  · rfl

variable (T : Type) [Fintype T] [DecidableEq T]
  (u f : YoungDiagram → ℕ) (k : ℝ) (a : YoungDiagram → ℝ)

def coeff (μ : YoungDiagram) : ℝ := a μ / √(k * u μ * f μ)

omit [DecidableEq T] in
/-- Equality to the normalized Bell-bank formula, with the scalar absorbed. -/
theorem coeff_bell [Nonempty T] (n : ℕ) (μ : YoungDiagram) :
    coeff u f 1 a μ =
      a μ * √((Fintype.card T : ℝ) ^ n / ((u μ : ℝ) * f μ)) /
        √((Fintype.card T : ℝ) ^ n) := by
  rw [bell_factor (by positivity), coeff, one_mul]

theorem scaled_trace (n : ℕ) (hk : 0 < k)
    (h : ∀ μ ∈ shapes n, a μ ≠ 0 →
      (schur T n μ).trace = (u μ : ℂ) * f μ ∧ 0 < u μ ∧ 0 < f μ) :
    ((central T n (coeff u f k a))ᴴ * central T n (coeff u f k a)).trace =
      (((∑ μ ∈ shapes n, a μ ^ 2) / k : ℝ) : ℂ) := by
  rw [central_square, Matrix.trace_sum, Finset.sum_div, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  by_cases ha : a μ = 0
  · simp [coeff, ha]
  obtain ⟨ht,hu,hf⟩ := h μ hμ ha
  rw [ht, coeff]
  simpa only [Complex.ofReal_natCast] using trace_factor (Nat.cast_pos.mpr hu)
    (Nat.cast_pos.mpr hf) hk (a μ)

theorem central_eq_of_apply {A B : CMatrix (Words n T)}
    (h : ∀ μ ∈ shapes n, A * schur T n μ = B * schur T n μ) : A = B := by
  calc
    A = A * ∑ μ ∈ shapes n, schur T n μ := by rw [schur_sum, Matrix.mul_one]
    _ = B * ∑ μ ∈ shapes n, schur T n μ := by
      rw [Matrix.mul_sum, Matrix.mul_sum]
      exact Finset.sum_congr rfl h
    _ = B := by rw [schur_sum, Matrix.mul_one]

theorem coeff_sum (n : ℕ) (μ : YoungDiagram) :
    coeff u f k (Sine.children n a) μ =
      ∑ ν ∈ shapes (n+1), if Branch μ ν then
        a ν / √(k * u μ * f μ) else 0 := by
  simp only [coeff, Sine.children, Finset.sum_div, ite_div, zero_div]

end

end QuantumSwitch.Port
