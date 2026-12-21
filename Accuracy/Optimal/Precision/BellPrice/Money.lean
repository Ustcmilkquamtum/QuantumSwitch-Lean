import Accuracy.Optimal.Precision.BellPrice.Forms

/-! # Common constants for ordinary and differentiated rows -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Shared.ColumnSite

namespace Double

def premium (K : ℕ) (B A D : ℝ) := 1 + ‖fee K B‖^2 * A * D

variable {A B D v : ℝ}

theorem premium_one (K : ℕ) (B : ℝ) (ha : 1 ≤ A) (hd : 1 ≤ D) :
    1 ≤ premium K B A D := by
  have ha' := zero_le_one.trans ha
  have hd' := zero_le_one.trans hd
  exact le_add_of_nonneg_right (by positivity)

theorem root_price [NeZero k] (hL : Real.sqrt k ≤ load q k) (hd : 1 ≤ D)
    (h : v ≤ D * (((k:ℝ)+load q k)/k)^2) :
    Real.sqrt v ≤ D * (((k:ℝ)+load q k)/k) := by
  have hL' := zero_le_one.trans (one_load hL)
  have hd' := zero_le_one.trans hd
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,h.trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by decide)) (sq_nonneg _)

theorem ordinary_scalar [NeZero k] (K : ℕ) (B : ℝ) (hL : Real.sqrt k ≤ load q k)
    (ha : 1 ≤ A) (hd : 1 ≤ D) (h : v ≤ D * (((k:ℝ)+load q k)/k)) :
    k * (‖fee K B‖^2 * v) ≤ premium K B A D * (k+load q k) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hL' := zero_le_one.trans (one_load hL)
  have hd' := zero_le_one.trans hd
  calc
    _ ≤ k * (‖fee K B‖^2 * (D * (((k:ℝ)+load q k)/k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) hk.le
    _ = ‖fee K B‖^2 * D * (k+load q k) := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold premium
      linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg (sq_nonneg ‖fee K B‖) hd')]

theorem pulse_scalar [NeZero k] (K : ℕ) (B : ℝ) (hL : Real.sqrt k ≤ load q k)
    (h : v ≤ A*q*k*(D * (((k:ℝ)+load q k)/k))) :
    k * (‖fee K B‖^2 * v) ≤ premium K B A D * q * k * (k+load q k) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hL' := zero_le_one.trans (one_load hL)
  calc
    _ ≤ k * (‖fee K B‖^2 * (A*q*k*(D * (((k:ℝ)+load q k)/k)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) hk.le
    _ = ‖fee K B‖^2 * A * D * q * k * (k+load q k) := by field_simp
    _ ≤ _ := by
      unfold premium
      gcongr
      exact le_add_of_nonneg_left (by norm_num)

end Double


end QuantumSwitch.Accuracy.Optimal.Precision
