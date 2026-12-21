import Accuracy.Optimal.Moderate.EndLoss

/-! # Matrix coefficients with arbitrary length and with no row restriction -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k h g : ℕ} {G : Type} {X Y I J : Finset (Fin n)} {s t : Fin n}

variable {a b d j : Bit} {r : Bit → ℕ} {u v : Dense k n G}

def letterRate (k : ℕ) (r : Bit → ℕ) := 64 * (rowRate k (r 0) * rowRate k (r 1))

def freeRows (n : ℕ) (_ : Bit) := n+1

theorem letterRate_nonneg (k : ℕ) (r : Bit → ℕ) : 0 ≤ letterRate k r :=
  mul_nonneg (by norm_num) (mul_nonneg (rowRate_nonneg _ _) (rowRate_nonneg _ _))

theorem stepCost_power (k j : ℕ) (r : Bit → ℕ) :
    stepCost k r ^ (j+1) = (k:ℝ)^(2*j+2) * letterRate k r ^ (j+1) := by
  rw [show 2*j+2 = 2*(j+1) by omega,pow_mul,← mul_pow]
  congr 1
  unfold stepCost letterRate
  ring

theorem freeRows_pos (n : ℕ) (d : Bit) : 0 < freeRows n d := Nat.succ_pos _

theorem stable_free (a : Bit) (v : Dense k n G) : Stable a (freeRows n) v := by
  intro c d
  apply (block_fix_iff _).mpr
  intro x
  apply rowCut_fixed_of_sym_zero
  intro I hI
  have hi : I.card ≤ (bandAt c a d).card := by simpa using Finset.card_le_univ I
  have hc : (bandAt c a d).card ≤ n := by simpa using Finset.card_le_univ (bandAt c a d)
  unfold freeRows at hI
  omega

variable [Fintype G] [NeZero k] {M : CMatrix (Pair k)} {x y : ℝ}

theorem travel_bound (w : List Bool) (hr : ∀ i, 0 < r i)
    (hu : Stable 1 r u) (hv : Stable 0 r v)
    (hx : 0 ≤ x) (hw : weight u * weight v ≤ x^2) (hy : 0 ≤ y) (hm : Bound (y^2) M) :
    ‖overlap u (travel X Y w M v)‖ ≤
      x * y * ((k:ℝ)^(2*w.length+2) * letterRate k r ^ (w.length+1)) := by
  rw [← stepCost_power]
  have hs := stepCost_nonneg k r
  apply le_of_sq_le_sq _ (by positivity)
  refine ((travel_truncated (X := X) (Y := Y) w hr (sq_nonneg _) hm).bound hu hv).trans ?_
  calc
    _ = weight u * weight v * (y^2 * (stepCost k r ^ (w.length+1))^2) := by
      rw [← pow_mul,show (w.length+1)*2 = 2*w.length+2 by omega]
      ring
    _ ≤ x^2 * (y^2 * (stepCost k r ^ (w.length+1))^2) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by ring

theorem travel_uncapped (w : List Bool)
    (hx : 0 ≤ x) (hw : weight u * weight v ≤ x^2) (hy : 0 ≤ y) (hm : Bound (y^2) M) :
    ‖overlap u (travel X Y w M v)‖ ≤
      x * y * ((k:ℝ)^(2*w.length+2) * letterRate k (freeRows n) ^ (w.length+1)) :=
  travel_bound w (freeRows_pos n) (stable_free _ _) (stable_free _ _) hx hw hy hm


end QuantumSwitch.Accuracy.Optimal.Moderate
