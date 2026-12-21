import Accuracy.Optimal.Moderate.Upper.Model

/-! # The total timing cost under the two chosen cutoffs -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Upper
open Thresholds

set_option maxHeartbeats 1200000

variable {k n : ℕ} {L p ε : ℝ} (E : Band k n L p ε)

namespace Band

include E

theorem timing_formula (f g : ℝ) :
    timePrice k n p f g =
      384 * f * k^4 + 128 * f * g * k^4 +
      (48 * p * ((n:ℝ)^4 * k^2 * Real.exp (-(k:ℝ))) +
        384 * ((n:ℝ)^5 * k^5 * Real.exp (-(k:ℝ))) +
        192 * g * ((n:ℝ)^2 * k^5 * Real.exp (-(k:ℝ))) +
        768 * ((n:ℝ)^4 * k^11 * Real.exp (-(k:ℝ)))) := by
  have hk := E.dim_pos
  simp only [timePrice,Trial.packedLoss,Trial.distinctCost,Trial.jointHeadRisk,Trial.jointRisk]
  conv_rhs =>
    lhs
    rw [show (384:ℝ) * f * k^4 = 96 * f * ((2:ℝ)*k^2)^2 by ring,
      show (128:ℝ) * f * g * k^4 = 64 * f*g*((2:ℝ)*k^2)*k^2 by ring,
      ← E.paid]
  field_simp
  ring

theorem timing_le {f g : ℝ} (hg : 0 ≤ g)
    (hf' : f ≤ 10^47 * L) (hg' : g ≤ 10^47) :
    timePrice k n p f g ≤ 10^100 * (L * k^4) := by
  have hL := zero_le_one.trans E.lower
  have hp := E.positive
  rw [E.timing_formula]
  calc
    _ ≤ 384 * (10^47 * L) * k^4 + 128 * (10^47 * L) * 10^47 * k^4 +
      (48 * 1 * 1 + 384 * 1 + 192 * 10^47 * 1 + 768 * 1) := by
      have h1 := E.error 4 2 (by decide)
      have h2 := E.error 5 5 (by decide)
      have h3 := E.error 2 5 (by decide)
      have h4 := E.error 4 11 (by decide)
      have h5 := E.unit
      gcongr
    _ ≤ _ := by
      linarith only [one_le_mul_of_one_le_of_one_le E.lower (one_le_pow₀ E.dim (n:=4))]

theorem root_le {a : ℝ} (ha : a ≤ 10^100 * (L * k^4)) :
    debit k * (2 * Real.sqrt (2*ε) * Real.sqrt a) ≤ 1/10^45 * p := by
  have hL := E.lower
  have hk := E.dim_pos
  have hp := E.positive
  have he := E.pos
  have hv : 0 ≤ 10^100 * (L * k^4) := by positivity
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha) (by positivity :
      (0 : ℝ) ≤ 2*Real.sqrt (2*ε))) (debit_nonneg k))
  apply le_of_sq_le_sq _ (by positivity)
  rw [debit,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hv]
  have he' := mul_le_mul_of_nonneg_right E.small (sq_nonneg p)
  have he'' : L*ε ≤ 1/10^200 * p^2 := by
    convert he' using 1
    rw [show L^3 * ε * p^2 = L*ε*(L*p)^2 by ring,E.prob]
    ring
  field_simp
  nlinarith only [he'', sq_nonneg p]

end Band

end QuantumSwitch.Accuracy.Optimal.Moderate.Upper
