import QuantumSwitch.Gaussian.Count

/-! # Dimension gain from surviving contractions and the two square Wishart sums -/

open Equiv Matrix MeasureTheory Finset
noncomputable section
namespace QuantumSwitch.Gaussian

theorem recover_power {s p u : ℕ} (hs : s ≤ 2*p) (hu : s ≤ u + p)
    {r k : ℝ} (hr : 1 ≤ r) (hk : r ≤ k) :
    r^p * k^s ≤ k^(2*p) * r^u := by
  have hr₀ : 0 ≤ r := by linarith
  have hk₀ := hr₀.trans hk
  have hh : r^p ≤ k^(2*p-s) * r^u := by
    refine (pow_le_pow_right₀ hr (show p ≤ 2*p-s+u by omega)).trans ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀ hk _) (by positivity)
  refine (mul_le_mul_of_nonneg_right hh (pow_nonneg hk₀ s)).trans_eq ?_
  rw [mul_right_comm,← pow_add,Nat.sub_add_cancel hs]

theorem gain {r k p : ℕ} (hr : 0 < r) (hk : r ≤ k) (σ τ : Perm (Fin p))
    (h : survives σ τ) :
    (r:ℝ)^p * dimensionFactor k r σ τ ≤ (k:ℝ)^(2*p) * (loops r σ * loops r τ) := by
  have hc : internalCount σ τ ≤ 2*p := by
    simpa only [internalCount,Fintype.card_fin] using three_cycles σ τ h
  have he : internalCount σ τ ≤ (cycles σ + cycles τ) + p := by
    unfold internalCount
    exact Nat.add_le_add_left (by simpa using cycles_le (σ⁻¹ * τ)) _
  have h₀ := recover_power hc he (show (1:ℝ) ≤ r by exact_mod_cast hr)
    (show (r:ℝ) ≤ k by exact_mod_cast hk)
  rw [dimensionFactor,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h₀ (by positivity)).trans_eq ?_
  simp only [loops,externalCount,pow_add]
  ring

open Classical in
theorem separated_sum {r k p : ℕ} (hr : 0 < r) (hk : r ≤ k) :
    (r:ℝ)^p * (∑ σ : Perm (Fin p), ∑ τ,
      if survives σ τ then dimensionFactor k r σ τ else 0) ≤
      (k:ℝ)^(2*p) * (∑ σ : Perm (Fin p), loops r σ)^2 := by
  rw [sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_le_sum fun σ _ => sum_le_sum fun τ _ => ?_
  split
  · exact gain hr hk σ τ ‹_›
  rw [mul_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (loops_nonneg _ _) (loops_nonneg _ _))

theorem trace_expectation (K R : Type) [Fintype K] [Fintype R] [Nonempty R]
    [DecidableEq K] [DecidableEq R] (hk : Fintype.card R ≤ Fintype.card K) :
    let p := 2*Fintype.card R
    (Fintype.card R:ℝ)^p * (∫ z, (centeredTrace p z).re ∂doubles ((K × R) × K)) ≤
      (Fintype.card K:ℝ)^(2*p) * (Fintype.card R * (648 * (Fintype.card R:ℝ))^p)^2 := by
  dsimp only
  rw [centered_moment K R (by positivity)]
  refine (separated_sum Fintype.card_pos hk).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => loops_nonneg _ _) (loop_bound R) 2) (by positivity)

end QuantumSwitch.Gaussian
