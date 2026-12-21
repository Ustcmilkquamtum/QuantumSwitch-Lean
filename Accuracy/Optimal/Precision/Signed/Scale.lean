import Accuracy.Optimal.Precision.Signed.Induct
import Accuracy.Optimal.Precision.Radius

/-! # Choosing the tilt uniformly above a fixed threshold -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable [NeZero k] {c B t : ℝ}

def timed (q k : ℕ) : ℝ := 1/2 * Real.sqrt (k / (k + load q k))

def rate (K : ℕ) (c B : ℝ) := 8 * B^2 * monitorCost K c + 4 * B^2 + 1

theorem large_rate (K : ℕ) (c B : ℝ) : 1 ≤ rate K c B := by
  unfold rate
  have hm : 0 ≤ monitorCost K c := by linarith [monitorCost_ge K c]
  linarith [show 0 ≤ 8 * B^2 * monitorCost K c by positivity,sq_nonneg B]

theorem control_gain (ha : 0 ≤ t) (hb : t ≤ 1/2) :
    0 ≤ gain t ∧ gain t ≤ 2*t^2 := by
  have ht : 1/2 ≤ 1-t^2 := by nlinarith
  rw [gain]
  exact ⟨div_nonneg (sq_nonneg _) (by linarith),
    (div_le_iff₀ (by linarith : 0 < 1-t^2)).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg t)])⟩

theorem charge_le (hk : 32*B^2 ≤ (k:ℝ)) (ha : 0 ≤ t) (hb : t ≤ 1/2) :
    chargeRate k B (gain t) ≤ 1/4 := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos _
  have hn := (control_gain ha hb).2
  rw [chargeRate]
  calc
    _ ≤ 1 * 2 * (B^2 * (2/(k:ℝ))) := by gcongr; nlinarith
    _ ≤ 1/4 := by field_simp; nlinarith

theorem total_cost (K : ℕ) (hc : 0 < c) (hL : Real.sqrt k ≤ load q k)
    (ha : 0 ≤ t) (hb : t ≤ 1/2) (B : ℝ) :
    (Fintype.card (Key K):ℝ) * (6 * chargeRate k B (gain t) * radius k q c) +
      q * burn k B (gain t) ≤ rate K c B * load q k * t^2 := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos _
  obtain ⟨hg,hg'⟩ := control_gain ha hb
  have hm : 0 ≤ monitorCost K c := by linarith [monitorCost_ge K c]
  have hl : 0 ≤ load q k := zero_le_one.trans (one_load hL)
  have hη : 0 ≤ chargeRate k B (gain t) := by unfold chargeRate; positivity
  rw [show (Fintype.card (Key K):ℝ) * (6 * chargeRate k B (gain t) * radius k q c) =
    Fintype.card (Key K) * (6 * (radius k q c:ℝ)) * chargeRate k B (gain t) by ring]
  refine (add_le_add (mul_le_mul_of_nonneg_right (monitorCost_bound K hc hL) hη) le_rfl).trans ?_
  calc
    _ = (4*B^2*monitorCost K c+2*B^2) * load q k * gain t := by
      unfold chargeRate burn load
      field_simp
      ring
    _ ≤ (4*B^2*monitorCost K c+2*B^2) * load q k * (2*t^2) := by gcongr
    _ ≤ _ := by unfold rate; nlinarith only [mul_nonneg hl (sq_nonneg t)]


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
