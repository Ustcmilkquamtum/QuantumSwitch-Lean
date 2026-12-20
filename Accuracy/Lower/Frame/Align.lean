import Accuracy.Lower.Frame.HaarError
import Accuracy.Lower.Frame.Reverse

/-!
# Comparing the same physical pair on the two controls

A pair in logical order on control zero is in reverse order on
control one. The exchange of reference and returned data turns the
latter test into the former. Use the ordered norm estimates before
taking the difference of the two trajectories.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} {C : Protocol k n} {ε : ℝ}

private theorem ordered_error [NeZero k] {v w : State C} (hk : k^2 ≤ n)
    (hv : weight v ≤ 16 * ε)
    (hw : weight w ≤ 1024 * (n : ℝ)^2 * ((k : ℝ)⁻¹)^2) :
    ‖overlap v w‖ ≤ 512 * errorScale n k ε := by
  have he : 0 ≤ ε := by linarith only [(weight_nonneg v).trans hv]
  have h := (overlap_sq v w).trans (mul_le_mul hv hw (weight_nonneg _) (by positivity))
  have hk' : (k : ℝ)^2 ≤ n := by exact_mod_cast hk
  have hn : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (errorScale_nonneg _ _ _))
  rw [errorScale, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine h.trans ?_
  calc
    _ = 16384 * ε * (n : ℝ)^2 * k^2 * ((k : ℝ)⁻¹)^4 := by field_simp; ring
    _ ≤ 512^2 * ε * (n : ℝ)^2 * n * ((k : ℝ)⁻¹)^4 := by
      gcongr
      norm_num
    _ = _ := by ring

namespace Location

def Aligned (C : Protocol k n) (A B : Location k n) (ε : ℝ) :=
  ∀ a : Bit, weight (reduced C B A 0 a - exchange C (reduced C A B 1 a)) ≤ 16 * ε

def forward (C : Protocol k n) (A B : Location k n) (I : Finset (Pair k))
    (P D : CMatrix (Pair k)) :=
  overlap (reduced C B A 0 0) (correlation C A B 0 1 I true P D (reduced C B A 0 1))

def mixed (C : Protocol k n) (A B : Location k n) (I : Finset (Pair k))
    (P D : CMatrix (Pair k)) :=
  reply C B A 0 0 1 I D P + forward C A B I P D

variable {A B : Location k n} {P D : CMatrix (Pair k)} {I : Finset (Pair k)}

theorem compare_controls [NeZero k] (hk : k^2 ≤ n)
    (hAB : Disjoint A.slots B.slots) (hI : SymmetricMask I)
    (hp : Bound 1 P) (hd : Bound 1 D) (he : Aligned C A B ε) :
    ‖forward C A B I P D - reply C A B 1 0 1 I P D‖ ≤ 1024 * errorScale n k ε := by
  let u := reduced C B A 0 0
  let v := reduced C B A 0 1
  let x := reduced C A B 1 0
  let y := reduced C A B 1 1
  let H := correlation C A B 0 1 I true P D
  let K := correlation C A B 0 1 I false D P
  let R := correlation C A B 1 0 I false (turn D) (turn P)
  have hkn : k ≤ n := le_trans (Nat.le_self_pow (by decide) k) hk
  have hv : weight (H v) ≤ 1024 * (n : ℝ)^2 * ((k : ℝ)⁻¹)^2 := by
    have h := correlation_bound hkn (fits_second hAB.symm) (B.fits_first A)
      hAB (show (0 : Bit) ≠ 1 by decide) I true hp hd
      (trajectory_mem C (B.base A) 0 1) (Q_adjoint_bound 0 B.V 1)
    rw [trajectory_weight, mul_one] at h
    exact h
  have hx : weight (exchange C (R x)) ≤ 1024 * (n : ℝ)^2 * ((k : ℝ)⁻¹)^2 := by
    rw [exchange_weight]
    have h := correlation_bound hkn (A.fits_first B) (fits_second hAB)
      hAB (show (1 : Bit) ≠ 0 by decide) I false (turn_bound hd) (turn_bound hp)
      (trajectory_mem C (A.base B) 1 0) (Q_adjoint_bound 1 A.V 0)
    rw [trajectory_weight, mul_one] at h
    exact h
  have h₁ := ordered_error hk (he 0) hv
  have h₂ : ‖overlap (exchange C (R x)) (v - exchange C y)‖ ≤ 512 * errorScale n k ε := by
    rw [overlap_flip (v - exchange C y) (exchange C (R x)), RCLike.norm_conj]
    exact ordered_error hk (he 1) hx
  have hR (z : State C) : overlap (exchange C x) (H z) = overlap (exchange C (R x)) z := by
    have hh : H z = exchange C (K (exchange C z)) := by
      rw [show exchange C (K (exchange C z)) = H (exchange C (exchange C z)) from
        correlation_exchange A B 0 1 I D P (exchange C z), exchange_exchange]
    rw [hh, exchange_pair, show overlap x (K (exchange C z)) =
      overlap (R x) (exchange C z) from correlation_adjoint A B 0 1 hI false D P x _]
    exact (exchange_pair (R x) (exchange C z)).symm
  have ha : overlap x (K y) = overlap (exchange C (R x)) (exchange C y) := by
    rw [exchange_pair]
    exact correlation_adjoint A B 0 1 hI false D P x y
  have ht : forward C A B I P D - reply C A B 1 0 1 I P D =
      overlap (u - exchange C x) (H v) + overlap (exchange C (R x)) (v - exchange C y) := by
    change overlap u (H v) - overlap x (K y) = _
    rw [overlap_sub_left, overlap_sub_right, hR, ha, sub_add_sub_cancel]
  rw [ht]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

end Location
end QuantumSwitch.Accuracy.Lower.Frame
