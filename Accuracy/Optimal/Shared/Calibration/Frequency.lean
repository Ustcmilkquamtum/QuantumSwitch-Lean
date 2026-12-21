import Accuracy.Optimal.Shared.Calibration.Separation

/-! # Exponentially likely simultaneous separation at a positive rank fraction -/

open Matrix QIT MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n m q j : ℕ} {r δ M : ℝ}

theorem count_exponent (q k m : ℕ) :
    (netCount q k m:ℝ) ≤ 2 * Real.exp (2*k*m*(2*q+10)) := by
  unfold netCount
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (h _) _)
    (pow_le_pow_left₀ (by positivity) (h _) _) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  congr 1
  ring

theorem failure_exponent (hr : 0 < r) :
    ((n:ℝ) * (netCount q k m:ℝ))^2 * (4 * (Real.exp (-(j:ℝ)) * (2+r) / r)) ≤
    Real.exp (4*n + 4*(2+r)/r + 4*k*m*(2*q+10) - j) := by
  have h (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h₁ : (n:ℝ) * netCount q k m ≤
      Real.exp (2*n) * Real.exp (2*k*m*(2*q+10)) := by
    refine (mul_le_mul_of_nonneg_left (count_exponent q k m) (by positivity : 0 ≤ (n:ℝ))).trans ?_
    rw [← mul_assoc,mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (h _) (by positivity)
  have h₂ : 4 * (Real.exp (-(j:ℝ)) * (2+r) / r) ≤
      Real.exp (4*(2+r)/r) * Real.exp (-(j:ℝ)) := by
    exact (show _ = 4*(2+r)/r * Real.exp (-(j:ℝ)) by ring).trans_le
      (mul_le_mul_of_nonneg_right (h _) (by positivity))
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _) h₂ (by positivity)
    (by positivity)).trans_eq ?_
  rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem spreadOut_likely (n : ℕ) (hd : 0 < δ) (hM : 0 < M) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      (draws (Pair k) n).real {p | SpreadOut ⌊α*k⌋₊ δ p}ᶜ ≤ Real.exp (-M*k) := by
  let r := δ/16
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨q,hq⟩ := exists_nat_gt (4/δ)
  have hq' : 0 < q := by exact_mod_cast (by positivity : 0 < 4/δ).trans hq
  have hd' : 8*r + 2*(q:ℝ)⁻¹ ≤ δ := by
    have h := (one_div_le_one_div_of_le (by positivity) hq.le)
    rw [one_div,one_div,inv_div] at h
    unfold r
    linarith
  let β := (r/(2*spread n))^2
  have hs := spread_pos n
  have hβ : 0 < β := by unfold β; positivity
  let U := 2*(q:ℝ)+10
  have hu : 0 < U := by unfold U; positivity
  let α := β/(8*U)
  have hα : 0 < α := by unfold α; positivity
  let C := 4*n + 4*(2+r)/r
  have hc : 0 ≤ C := by unfold C; positivity
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt (2*(C+M+1)/β)
  refine ⟨α,hα,?_⟩
  filter_upwards [eventually_ge_atTop k₀] with k hk
  intro _
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hz : 2*(C+M+1) ≤ (k:ℝ)*β :=
    (div_le_iff₀ hβ).mp (hk₀.le.trans (by exact_mod_cast hk))
  let j := ⌊β*k^2⌋₊
  have hj₀ : β*(k:ℝ)^2 < j+1 := Nat.lt_floor_add_one _
  have hj : 0 < j := by
    have h := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (k:ℝ))
    have hc' := mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ 2*(C+M+1))
    have hh : 0 < (j:ℝ) := by nlinarith
    exact_mod_cast hh
  have hdist : 2*(spread n * Real.sqrt (j / (k:ℝ)^2)) ≤ r := by
    rw [← mul_assoc,← le_div_iff₀' (by positivity)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,(div_le_iff₀ (by positivity)).mpr
      (Nat.floor_le (by positivity))⟩
  refine (spreadOut_failure hq' hr hj hd' hdist).trans
    ((failure_exponent hr).trans (Real.exp_le_exp.mpr ?_))
  change C + 4*k*↑⌊α*k⌋₊*U - j ≤ -M*k
  have ha : 4*k*↑⌊α*k⌋₊*U ≤ β*k^2/2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.floor_le (by positivity : 0 ≤ α*k)) (by positivity : 0 ≤ 4*(k:ℝ))) hu.le).trans_eq ?_
    unfold α
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (k:ℝ)),
    mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ C+1)]

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
