import Accuracy.Optimal.Precision.Impact
import Accuracy.Optimal.Precision.Applied

/-!
# Detecting a nonnegligible response for a physical protocol

The selected setting is a realization of the private metric itself.
Every orientation, retirement and public test used in this statement
has already been constructed on the physical circuit.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000
open Shared

variable [NeZero k] [NeZero K] {q : ℕ} {ε c B : ℝ}

def price (q k : ℕ) : ℝ := (4 * k * (load q k)^2)⁻¹

theorem price_pos (h : Real.sqrt k ≤ load q k) : 0 < price q k := by
  have hl := zero_lt_one.trans_le (one_load h)
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  unfold price
  positivity

theorem price_small (h : Real.sqrt k ≤ load q k) : price q k ≤ 1/2 := by
  have hl := one_load h
  have hk : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr (NeZero.pos k)
  rw [price,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith only [hk,mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n := 2))
    (Nat.cast_nonneg k)]

theorem price_long (h : Real.sqrt k ≤ load q k) : price q k ≤ 1 / Real.sqrt (k * load q k) := by
  have hl := one_load h
  have hm := one_mass h
  have hs := Real.one_le_sqrt.mpr hm
  rw [price,← one_div]
  apply one_div_le_one_div_of_le (zero_lt_one.trans_le hs)
  nlinarith only [hs,hm,Real.sq_sqrt (zero_le_one.trans hm),
    mul_le_mul_of_nonneg_left hl (zero_le_one.trans hm)]

def hurdle (k q : ℕ) (ε : ℝ) :=
  ((load q k)^3 + k * (load q k)^2) * ε

theorem price_cost (h : Real.sqrt k ≤ load q k) (hε : 0 ≤ ε) :
    16384 * ε / price q k ≤ 65536 * hurdle k q ε := by
  rw [price,div_inv_eq_mul,hurdle]
  have hl : 0 ≤ load q k := zero_le_one.trans (one_load h)
  linarith only [mul_nonneg (pow_nonneg hl 3) hε]

theorem detect (C : Circuit k K (2*q)) (hs : Simulates C ε) (hε : 0 ≤ ε)
    (hk : Fintype.card (Prior.Index K) ≤ k) (h : Real.sqrt k ≤ load q k)
    (O : Angles k K) (hc : 0 < c) (hc' : c ≤ 1/2) (hB : 1 ≤ B) (hO : CalibrationCode O c B)
    (hb : hurdle k q ε ≤ 1/524288) :
    ∃ (G : Geometry k) (a : Tag K), Prior.Allowed O (price q k) G ∧
      1/4 < ‖(ceilingSetting G O hc hc' hB hO h).impact C a‖ := by
  by_contra! H
  have hu : ∀ G, Prior.Allowed O (price q k) G → ‖Prior.average C O G‖ ≤ 1/4 := by
    intro G hG
    exact (ceilingSetting G O hc hc' hB hO h).average_bound C (fun a => H G a hG)
  have hp := Prior.lower C O hs hO.1 hk hε (price_pos h) (price_small h) hu
  linarith only [hp,hb,price_cost h hε]

end QuantumSwitch.Accuracy.Optimal.Precision
