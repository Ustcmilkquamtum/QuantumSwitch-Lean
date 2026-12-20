import Accuracy.Lower.Dephase
import Accuracy.Lower.Mass

/-!
# One-query estimates for a marked dephasing environment

These inequalities keep the quantum memory arbitrary. In the last
marked query the two summands have disjoint support. In the first one a
quadratic estimate absorbs their small overlap into a factor 1+3|z|².
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower

open Matrix QIT
open scoped Kronecker

def gain (z : ℂ) : ℝ := 1 + 3 * ‖z‖ ^ 2

theorem gain_ge_one (z : ℂ) : 1 ≤ gain z := by
  unfold gain; nlinarith [sq_nonneg ‖z‖]

theorem gain_pos (z : ℂ) : 0 < gain z := lt_of_lt_of_le zero_lt_one (gain_ge_one z)

theorem gain_on_circle (m : ℕ) (hm : 0 < m) {z : ℂ} (hz : ‖z‖ = (Real.sqrt m)⁻¹) :
    gain z ^ m ≤ Real.exp 3 := by
  have he : gain z ≤ Real.exp (3 * (m : ℝ)⁻¹) := by
    rw [gain, hz, inv_pow, Real.sq_sqrt (by positivity), add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (gain_pos z).le he m).trans ?_
  rw [← Real.exp_nat_mul]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [mul_left_comm, mul_inv_cancel₀ hm', mul_one]

variable {R : Register}

theorem memory_tilt (z : ℂ) (v : Bit × R → ℂ) (r i : Bit) (u : R) :
    (memory R (tilt z) r *ᵥ v) (i,u) = (if i = r then 1 else z) * v (r,u) := by
  simp [memory, tilt, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

theorem memory_mark (z : ℂ) (e : Bool) (v : Bit × R → ℂ) (r i : Bit) (u : R) :
    (memory R (mark e (tilt z)) r *ᵥ v) (i,u) =
      if e then (if r = 0 then 0 else (if i = 0 then 1 else z) * v (0,u))
      else (if r = 0 then (if i = 1 then 1 else z) * v (1,u) else 0) := by
  cases e <;> fin_cases r
  · exact memory_tilt z v 1 i u
  · simp [memory, mark]
  · simp [memory, mark]
  · exact memory_tilt z v 0 i u

private theorem weight_split (v : Bit × R → ℂ) :
    weight v = ∑ u, (‖v (0,u)‖ ^ 2 + ‖v (1,u)‖ ^ 2) := by
  simp only [weight, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]

private theorem sum_bit (f : Bit → Bit × R → ℂ) :
    ∑ r, weight (f r) =
      ∑ u, (‖f 0 (0,u)‖ ^ 2 + ‖f 0 (1,u)‖ ^ 2 +
          (‖f 1 (0,u)‖ ^ 2 + ‖f 1 (1,u)‖ ^ 2)) := by
  simp only [weight_split, Fin.sum_univ_two, Finset.sum_add_distrib]
  ac_rfl

theorem weight_query (z : ℂ) (v : Bit × R → ℂ) :
    ∑ r, weight (memory R (tilt z) r *ᵥ v) = (1 + ‖z‖ ^ 2) * weight v := by
  rw [sum_bit, weight_split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [memory_tilt]
  ring

theorem weight_none (v : Bit × R → ℂ) :
    ∑ r, weight (memory R plain r *ᵥ v) = weight v := by
  simpa [plain] using weight_query 0 v

theorem weight_young (z x y : ℂ) :
    ‖x + z * y‖ ^ 2 + ‖z * x + y‖ ^ 2 ≤ gain z * (‖x‖ ^ 2 + 3 * ‖y‖ ^ 2) := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x (z * y)) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (z * x) y) 2
  rw [norm_mul] at h₁ h₂
  unfold gain
  nlinarith only [h₁, h₂, sq_nonneg (‖z‖ * ‖x‖ - ‖y‖), sq_nonneg (‖z‖ * ‖y‖)]

theorem weight_last (e : Bool) (b v : Bit × R → ℂ) :
    ∑ r, weight (memory R plain r *ᵥ b + memory R (mark e plain) r *ᵥ v) ≤
      weight b + weight v := by
  rw [sum_bit, weight_split, weight_split, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  cases e <;> simp [plain, memory_mark, memory_tilt] <;>
    linarith [sq_nonneg ‖v (0,u)‖, sq_nonneg ‖v (1,u)‖]

theorem weight_first (z : ℂ) (e : Bool) (b v : Bit × R → ℂ) :
    ∑ r, weight (memory R (tilt z) r *ᵥ b + memory R (mark e (tilt z)) r *ᵥ v) ≤
      gain z * (weight b + 3 * weight v) := by
  rw [sum_bit, weight_split, weight_split, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  cases e
  · have hy := weight_young z (b (0,u)) (v (1,u))
    simp [memory_mark, memory_tilt]
    unfold gain at *
    nlinarith only [hy, sq_nonneg (‖z‖ * ‖b (1,u)‖), sq_nonneg ‖v (0,u)‖,
      sq_nonneg (‖z‖ * ‖v (0,u)‖)]
  · have hy := weight_young z (b (1,u)) (v (0,u))
    simp [memory_mark, memory_tilt]
    unfold gain at *
    nlinarith only [hy, sq_nonneg (‖z‖ * ‖b (0,u)‖), sq_nonneg ‖v (1,u)‖,
      sq_nonneg (‖z‖ * ‖v (1,u)‖)]

end QuantumSwitch.Accuracy.Lower
