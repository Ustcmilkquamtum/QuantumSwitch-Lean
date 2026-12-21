import Accuracy.Optimal.Precision.Setting
import Accuracy.Optimal.Ranges

/-!
# Choosing a common threshold

The history may use each pool up to q times. Choosing the ceiling of
4 k L / c suffices for all four intersected X cuts, with the same
threshold for Y, the raw B registers and the visible A records.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared

variable [NeZero k] [NeZero K] {q R : ℕ} {c B : ℝ}

def radius (k q : ℕ) (c : ℝ) := ⌈4 * k * load q k / c⌉₊

theorem one_load (h : Real.sqrt k ≤ load q k) : 1 ≤ load q k :=
  (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (NeZero.pos k))).trans h

theorem one_mass (h : Real.sqrt k ≤ load q k) : 1 ≤ (k : ℝ) * load q k :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (NeZero.pos k)) (one_load h)

theorem radius_le (hc : 0 < c) (h : Real.sqrt k ≤ load q k) :
    (radius k q c : ℝ) ≤ (4/c + 1) * (k * load q k) := by
  have hL : 0 ≤ load q k := zero_le_one.trans (one_load h)
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (k : ℝ) * load q k / c)).le.trans ?_
  have hv : 4 * k * load q k / c = 4/c * (k * load q k) := by ring
  rw [hv,add_mul,one_mul]
  exact add_le_add_right (one_mass h) _

theorem radius_ge (hc : 0 < c) (hc' : c ≤ 1/2) (h : Real.sqrt k ≤ load q k) :
    k ≤ radius k q c := by
  suffices (k : ℝ) ≤ radius k q c by exact_mod_cast this
  refine le_trans ?_ (Nat.le_ceil _)
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm 4,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [one_load h]) (Nat.cast_nonneg k)

theorem radius_budget (k q : ℕ) [NeZero k] (hc : 0 < c) :
    4 * (q : ℝ) ≤ c * k * radius k q c := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hs := (div_le_iff₀ hc).mp (Nat.le_ceil (4 * (k : ℝ) * load q k / c))
  have he : 4 * (q : ℝ) = 4 * k * load q k * k := by
    unfold load
    field_simp
  rw [he, show c * k * radius k q c = (radius k q c : ℝ) * c * k by ring]
  exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg k)

def ceilingSetting (G : Geometry k) (O : Angles k K) (hc : 0 < c)
    (hc' : c ≤ 1/2) (hB : 1 ≤ B) (hO : CalibrationCode O c B)
    (h : Real.sqrt k ≤ load q k) : Setting k K q (radius k q c) where
  G := G
  O := O
  c := c
  B := B
  calibration := hO
  radius := radius_ge hc hc' h
  large := hB
  small := hc'
  budget := radius_budget k q hc

def monitorCost (K : ℕ) (c : ℝ) : ℝ := max 4
  ((Fintype.card (Key K) : ℝ) * 6 * (4/c + 1))

theorem monitorCost_ge (K : ℕ) (c : ℝ) : 4 ≤ monitorCost K c := le_max_left _ _

theorem monitorCost_bound (K : ℕ) (hc : 0 < c) (h : Real.sqrt k ≤ load q k) :
    Fintype.card (Key K) * (6 * (radius k q c : ℝ)) ≤ monitorCost K c*k*load q k := by
  have ht := mul_le_mul_of_nonneg_left (radius_le hc h)
    (show 0 ≤ (Fintype.card (Key K) : ℝ) * 6 by positivity)
  rw [← mul_assoc ((Fintype.card (Key K) : ℝ) * 6) (4/c+1)] at ht
  rw [← mul_assoc]
  rw [mul_assoc (monitorCost K c)]
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (one_mass h)))

end QuantumSwitch.Accuracy.Optimal.Precision
