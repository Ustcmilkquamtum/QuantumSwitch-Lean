import Accuracy.Optimal.Moderate.Deep.Scale

/-! # Uniform costs of the uncapped diagrams and the cutoff derivatives -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open Prior Prior.Experiment Upper
variable {k n j : ℕ} {L p ε : ℝ} {R : Thresholds k}
namespace Upper.Band
variable (E : Band k n L p ε)

include E

theorem dim64 : 64 ≤ (k:ℝ) := (by norm_num : (64:ℝ) ≤ 10^150).trans E.large

theorem rough : roughStep k n ≤ (k:ℝ)^5 := by
  unfold roughStep
  rw [pow_succ]
  have h1 := le_self_pow₀ E.dim (by decide : 4 ≠ 0)
  have h2 := one_le_pow₀ E.dim (n:=4)
  linarith only [h1,h2,E.slots_le,mul_le_mul_of_nonneg_left E.dim64
    (show 0 ≤ (k:ℝ)^4 by positivity)]

theorem free : letterRate k (freeRows n) ≤ (k:ℝ)^10 := by
  let _ : NeZero k := ⟨by exact_mod_cast E.dim_pos.ne'⟩
  have h := stepCost_power k 0 (freeRows n)
  norm_num [free_stepCost] at h
  calc
    _ ≤ (k:ℝ)^2 * letterRate k (freeRows n) :=
      le_mul_of_one_le_left (letterRate_nonneg _ _) (one_le_pow₀ E.dim)
    _ = roughStep k n ^ 2 := h.symm
    _ ≤ ((k:ℝ)^5)^2 := pow_le_pow_left₀ (zero_le_one.trans (roughStep_one k n)) E.rough _
    _ = _ := by rw [← pow_mul]

theorem tail (hj : j ≤ k.sqrt+1) :
    6 * Real.exp (-(k:ℝ)/2) * letterRate k (freeRows n) ^ (j+1) ≤ ((k:ℝ)^4)⁻¹ := by
  calc
    _ ≤ (k:ℝ) * Real.exp (-(k:ℝ)/2) * ((k:ℝ)^10)^(j+1) := by
      have h := letterRate_nonneg k (freeRows n)
      gcongr
      · exact le_trans (by norm_num) E.dim64
      · exact E.free
    _ = (k:ℝ)^(10*(j+1)+1) * Real.exp (-(k:ℝ)/2) := by rw [← pow_mul,pow_succ]; ring
    _ ≤ _ := E.deep_error (by have := E.sqrt_pos; omega)

theorem guard (hj : j ≤ 2*k.sqrt+5) :
    (k:ℝ)^11 * leak k n j ≤ ((k:ℝ)^4)⁻¹ := by
  have hx : Real.exp (-(k:ℝ)) ≤ Real.exp (-(k:ℝ)/2) :=
    Real.exp_le_exp.mpr (by linarith [E.dim_pos])
  calc
    _ = 64 * (k:ℝ)^12 * (roughStep k n)^j * Real.exp (-(k:ℝ)) := by
      unfold leak Prior.C
      ring
    _ ≤ (k:ℝ) * k^12 * ((k:ℝ)^5)^j * Real.exp (-(k:ℝ)/2) := by
      have hr := zero_le_one.trans (roughStep_one k n)
      gcongr
      · exact E.dim64
      · exact E.rough
    _ = (k:ℝ)^(5*j+13) * Real.exp (-(k:ℝ)/2) := by rw [← pow_mul,pow_add]; ring
    _ ≤ _ := E.deep_error (by have := E.sqrt_pos; omega)


end Upper.Band
end QuantumSwitch.Accuracy.Optimal.Moderate
