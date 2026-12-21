import Accuracy.Optimal.Sectors.Calls
import Accuracy.Optimal.Precision.Radius

/-! # The manuscript retirement threshold for every load at least one -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open Precision

variable {K : ℕ} [NeZero k] [NeZero K] {c B : ℝ}

theorem ceiling_upper (hc : 0 < c) (h : 1 ≤ load q k) :
    (radius k q c : ℝ) ≤ (4/c+1)*(k*load q k) := by
  have hp : 0 ≤ load q k := zero_le_one.trans h
  have hk : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr (NeZero.pos k)
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (k:ℝ) * load q k / c)).le.trans ?_
  rw [show 4*k*load q k/c = 4/c*((k:ℝ)*load q k) by ring,add_mul,one_mul]
  exact add_le_add_right (one_le_mul_of_one_le_of_one_le hk h) _

omit [NeZero k] in
theorem ceiling_lower (hc : 0 < c) (hc' : c ≤ 1/2) (h : 1 ≤ load q k) :
    k ≤ radius k q c := by
  suffices (k:ℝ) ≤ radius k q c by exact_mod_cast this
  refine le_trans ?_ (Nat.le_ceil _)
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm 4,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [h,hc']) (Nat.cast_nonneg k)

theorem monitor_bound (K : ℕ) (hc : 0 < c) (h : 1 ≤ load q k) :
    Fintype.card (Key K) * (6 * (radius k q c : ℝ)) ≤ monitorCost K c*k*load q k := by
  have he := mul_le_mul_of_nonneg_left (ceiling_upper hc h)
    (show 0 ≤ (Fintype.card (Key K) : ℝ) * 6 by positivity)
  rw [← mul_assoc ((Fintype.card (Key K) : ℝ) * 6) (4/c+1)] at he
  rw [← mul_assoc, mul_assoc (monitorCost K c)]
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans h)))

def setup (G : Geometry k) (O : Angles k K) (hc : 0 < c) (hc' : c ≤ 1/2)
    (hB : 1 ≤ B) (hO : CalibrationCode O c B) (h : 1 ≤ load q k) :
    Setting k K q (radius k q c) where
  G := G
  O := O
  c := c
  B := B
  calibration := hO
  radius := ceiling_lower hc hc' h
  large := hB
  small := hc'
  budget := radius_budget k q hc

/-- A deterministic subset of any prefix, with an arbitrary fixed auxiliary tag. -/
def restrictTag (a : Tag K) (slots : Finset (Fin q)) (s : Fin q) : Option (Tag K) :=
  if s ∈ slots then some a else none

omit [NeZero K] in
theorem picks_restrict (a b : Tag K) (slots : Finset (Fin q)) (s : Fin q) :
    picks (restrictTag a slots s) b = true ↔ s ∈ slots ∧ a = b := by
  by_cases h : s ∈ slots <;> simp [picks,restrictTag,h]

end QuantumSwitch.Accuracy.Optimal.Sectors
