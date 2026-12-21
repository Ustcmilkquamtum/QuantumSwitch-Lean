import Accuracy.Optimal.Moments.ScaleChoice

/-! # Local and global costs at the selected order -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

namespace Scale
variable [NeZero k] {L A D r : ℝ} {z : ℂ} (h : Scale k m L ℓ A D r z)
include h

theorem base_weak : (m+m:ℕ)*(4*D*(2*‖z‖*(k*ℓ))) ≤ ((m:ℝ)/k)/ℓ/256 := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have ha := zero_lt_one.trans_le h.large
  have hl := zero_lt_one.trans_le h.ell
  refine h.base.trans ?_
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h.large (Nat.cast_nonneg m)]

theorem base_whole : (m+m:ℕ)*(4*D*wholeCost k ℓ z) ≤ ((m:ℝ)/k)/ℓ/64 := by
  have hx := zero_lt_one.trans_le h.ell
  unfold wholeCost
  linarith only [h.base_weak,show 0 ≤ ((m:ℝ)/k)/ℓ by positivity]

theorem fraction : (m:ℝ)/k ≤ 1 := by
  apply (div_le_one (by exact_mod_cast NeZero.pos k : 0 < (k:ℝ))).mpr
  exact_mod_cast h.order

theorem rate_small : (m+m:ℕ)*(4*D*wholeCost k ℓ z) ≤ 1/64 := by
  apply h.base_whole.trans
  gcongr
  exact (div_le_self (by positivity : 0 ≤ (m:ℝ)/k) h.ell).trans h.fraction

theorem bell_rate : (m+m:ℕ)*(4*D*bellCost k z) ≤ stepWidth k m L / 256 := by
  have hl := zero_lt_one.trans_le h.ell
  have hp := zero_lt_one.trans_le h.budget
  have h₂ : L ≤ ℓ^2 := (Real.sqrt_le_iff.mp h.wide).2
  have hh := div_le_div_of_nonneg_right h.base_weak hl.le
  calc
    _ = ((m+m:ℕ)*(4*D*(2*‖z‖*(k*ℓ)))) / ℓ := by unfold bellCost; field_simp
    _ ≤ _ := hh
    _ = ((m:ℝ)/k)/ℓ^2/256 := by ring
    _ ≤ ((m:ℝ)/k)/L/256 := by gcongr
    _ = _ := by unfold stepWidth; ring

theorem square_rate : ((m+m:ℕ)*(4*D*wholeCost k ℓ z))^2 ≤ stepWidth k m L / 4096 := by
  have hd := zero_lt_one.trans_le h.rate
  have hl := zero_lt_one.trans_le h.ell
  have hp := zero_lt_one.trans_le h.budget
  have h₂ : L ≤ ℓ^2 := (Real.sqrt_le_iff.mp h.wide).2
  have hx : ((m:ℝ)/k)^2 ≤ (m:ℝ)/k := by
    nlinarith [h.fraction,show 0 ≤ (m:ℝ)/k by positivity]
  refine (pow_le_pow_left₀ (by unfold wholeCost; positivity) h.base_whole 2).trans ?_
  rw [div_pow,div_pow,stepWidth,show (m:ℝ)/(k*L) = (m:ℝ)/k/L by ring,
    show (64:ℝ)^2 = 4096 by norm_num]
  gcongr

theorem inside :
    charge (m+m) D (wholeCost k ℓ z) (bellCost k z) (loss (stepWidth k m L)) ≤
      loss (stepWidth k m L)/4 := by
  have hd := h.loss_spec
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left h.rate_small hd.1,hd.1,hd.2.2.1,h.square_rate,h.bell_rate]

end Scale

end QuantumSwitch.Accuracy.Optimal.Moments
