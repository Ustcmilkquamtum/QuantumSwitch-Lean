import Accuracy.Optimal.Moments.Costs

/-! # The two boundary charges are proportional to the order divided by the budget -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

namespace Scale
variable [NeZero k] {L A D r : ℝ} {z : ℂ} (h : Scale k m L ℓ A D r z)
include h

theorem edge_square : ((m+m:ℕ)*(4*D*edgeCost k ℓ A z))^2 ≤ (m:ℝ)/(k^2*L) := by
  have hd := zero_lt_one.trans_le h.rate
  have ha := zero_lt_one.trans_le h.large
  have hl := zero_lt_one.trans_le h.ell
  have hp := zero_lt_one.trans_le h.budget
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have h₂ : L ≤ ℓ^2 := (Real.sqrt_le_iff.mp h.wide).2
  have hh := pow_le_pow_left₀ (by positivity) h.base 2
  rw [edgeCost,show (m+m:ℕ)*(4*D*(2*‖z‖*(Real.sqrt (A/k)*(k*ℓ)))) =
      ((m+m:ℕ)*(4*D*(2*‖z‖*(k*ℓ)))) * Real.sqrt (A/k) by ring,mul_pow,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  field_simp
  have hm : (m:ℝ) ≤ k := by exact_mod_cast h.order
  have ht := mul_le_mul hm h₂ hp.le hk.le
  have hv := mul_le_mul_of_nonneg_right h.large (show 0 ≤ (k:ℝ)*ℓ^2 by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg m),ht,hv,show 0 ≤ (k:ℝ)*ℓ^2 by positivity,
    show 0 ≤ (m:ℝ)*k*ℓ^2 by positivity]

theorem outer_pull : (m+m:ℕ)*(4*D*pullCost k ℓ A r z) ≤ (m:ℝ)/(k^2*L) := by
  have ha := zero_lt_one.trans_le h.large
  have hl := zero_lt_one.trans_le h.ell
  have hp := zero_lt_one.trans_le h.budget
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hr := h.weak
  rw [pullCost,show (m+m:ℕ)*(4*D*(2*‖z‖*(Real.sqrt ((A*r)^2/k)*(k*ℓ)))) =
      ((m+m:ℕ)*(4*D*(2*‖z‖*(k*ℓ)))) * Real.sqrt ((A*r)^2/k) by ring]
  refine (mul_le_mul_of_nonneg_right h.base (Real.sqrt_nonneg _)).trans ?_
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
  have he := h.small
  rw [Real.sqrt_mul hk.le] at he
  calc
    _ ≤ (m:ℝ)/(256*A*k*ℓ) * (A*(1/(Real.sqrt k * Real.sqrt L))/Real.sqrt k) := by gcongr
    _ = (m:ℝ)/(256*k^2*(ℓ*Real.sqrt L)) := by
      have e := Real.sq_sqrt hk.le
      field_simp
      nlinarith
    _ ≤ (m:ℝ)/(k^2*L) := by
      have hu : L ≤ ℓ*Real.sqrt L := by
        nlinarith only [Real.sq_sqrt hp.le,
          mul_le_mul_of_nonneg_right h.wide (Real.sqrt_nonneg L)]
      gcongr
      nlinarith

theorem outside :
    outerCharge (m+m) D (edgeCost k ℓ A z) (pullCost k ℓ A r z) ≤ 2*((m:ℝ)/(k^2*L)) := by
  unfold outerCharge
  linarith only [h.edge_square,h.outer_pull]

end Scale

end QuantumSwitch.Accuracy.Optimal.Moments
