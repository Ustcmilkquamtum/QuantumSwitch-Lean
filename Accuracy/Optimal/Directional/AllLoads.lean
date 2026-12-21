import Accuracy.Optimal.Directional.Budget
import Accuracy.Optimal.Directional.Readout

/-!
# The calibrated procedure at every admissible load

A ceiling of 4 k L / c supplies the retirement threshold, including
when 1 ≤ L < √k. All cost constants are fixed by the calibration.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

def constant (K : ℕ) (c H : ℝ) :=
  budgetFactor (Double.rate K c H) (slope H) + 1

theorem constant_positive (K : ℕ) (c H : ℝ) : 0 < constant K c H :=
  add_pos_of_nonneg_of_pos (budgetFactor_nonneg _ _) zero_lt_one

variable {R : ℕ} [NeZero k] [NeZero K] {c H L : ℝ} {X Y E : Register}

theorem procedure_uniform (S : Setting k K q R) (a : Tag K)
    (P : Deck (Device k K) X Y E q) (F : Frames k K) (r : P.live 0 → ℂ) (hr : weight r = 1)
    (U : Basis k) (hL : 1 ≤ L) (hq : load q k ≤ L) (hcap : Capacity K k R S.c L)
    (i : Fin (q+1)) {g d : Bit} (hgd : g ≠ d) :
    Uniform (prefixVector S a P F r U i) g d L (constant K S.c S.B) :=
  (paid S a P F r hr U hL hq hcap).uniform hL (Double.large_rate _ _ _)
    (slope_positive S.large) (slope_le S.large) i hgd

omit [NeZero k] in
theorem threshold (hc : 0 < c) (hc' : c ≤ 1/2) (hL : 1 ≤ load q k) :
    k ≤ radius k q c := by
  suffices (k : ℝ) ≤ radius k q c by exact_mod_cast this
  refine le_trans ?_ (Nat.le_ceil _)
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm 4,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)

def setup (G : Geometry k) (O : Angles k K) (hc : 0 < c) (hc' : c ≤ 1/2)
    (hH : 1 ≤ H) (hO : CalibrationCode O c H) (hL : 1 ≤ load q k) :
    Setting k K q (radius k q c) where
  G := G
  O := O
  c := c
  B := H
  calibration := hO
  radius := threshold hc hc' hL
  large := hH
  small := hc'
  budget := radius_budget k q hc

theorem setup_uniform (G : Geometry k) (O : Angles k K) (hc : 0 < c) (hc' : c ≤ 1/2)
    (hH : 1 ≤ H) (hO : CalibrationCode O c H) (hL : 1 ≤ load q k)
    (a : Tag K) (P : Deck (Device k K) X Y E q) (F : Frames k K)
    (r : P.live 0 → ℂ) (hr : weight r = 1) (U : Basis k) (i : Fin (q+1))
    {g d : Bit} (hgd : g ≠ d) :
    Uniform (prefixVector (setup G O hc hc' hH hO hL) a P F r U i)
      g d (load q k) (constant K c H) :=
  procedure_uniform _ a P F r hr U hL le_rfl (ceiling_capacity K hc hL) i hgd

end QuantumSwitch.Accuracy.Optimal.Directional
