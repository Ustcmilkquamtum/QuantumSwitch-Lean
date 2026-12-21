import Accuracy.Optimal.Sectors.RowPrice

/-! # An explicit exponential tail uniform in the query count -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

theorem height_large (hT : 1 ≤ T) (ht : 64 ≤ t) :
    64*(k:ℝ) ≤ (⌊t*k*T⌋₊:ℝ) + 1 := by
  have hp : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have he := mul_le_mul_of_nonneg_right ht hp
  exact (he.trans (le_mul_of_one_le_right (by positivity) hT)).trans
    (Nat.lt_floor_add_one _).le

theorem row_decay (hT : 1 ≤ T) (ht : 64 ≤ t) (hA : 48*A ≤ t) :
    rowPrice k (⌊t*k*T⌋₊ + 1) * Real.exp (12*A*k*T) ≤
      Real.exp (-(1/4)*t*k*T) := by
  let h := ⌊t*k*T⌋₊ + 1
  have he : 64*(k:ℝ) ≤ h := by simpa [h] using height_large (k:=k) hT ht
  have hh : t*k*T ≤ (h:ℝ) := by simpa [h] using (Nat.lt_floor_add_one (t*k*T)).le
  have hw : 2*k ≤ h := by exact_mod_cast (show 2*(k:ℝ) ≤ h by linarith)
  have hd := symDimension_decay hw (by norm_num : (0:ℝ) < 1)
    (by push_cast; linarith)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hl : 1 ≤ Real.log 4 := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 4)).mpr
    (Real.exp_one_lt_three.le.trans (by norm_num))
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA
    (Nat.cast_nonneg k)) (zero_le_one.trans hT)
  change 1 * (h:ℝ) / 2 + -Real.log 4 * h + 12*A*k*T ≤ _
  linarith only [hh,ha,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg h)]

theorem row_estimate [NeZero k] {v : Packed L k n X}
    (hp : ∀ w : Data k → ℂ, weight w = 1 →
      weight (onFrame X n (L.action (tilt w)) *ᵥ v) ≤ Real.exp (12*A*k*T))
    (hT : 1 ≤ T) (ht : 64 ≤ t) (hA : 48*A ≤ t) :
    weight (rowAbove L k n ⌊t*k*T⌋₊ X *ᵥ v) ≤ Real.exp (-(1/4)*t*k*T) :=
  (row_mean _ hp).trans (row_decay hT ht hA)

end QuantumSwitch.Accuracy.Optimal.Sectors
