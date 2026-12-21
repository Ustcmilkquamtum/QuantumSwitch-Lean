import Accuracy.Optimal.Precision.Signed.Product

/-! # Absorption of the aligned part, uniformly in the physical orientation -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable [NeZero k] {D : Plan k K} {c B : ℝ}

def aligned (D : Plan k K) (a d : Fin K) : CMatrix (Pair k) :=
  if a = d then D.t a • (D.P a ⊗ₖ D.Q a) else 0

def receipt (r : Bit) (H A : CMatrix (Pair k)) := foldPair r (Iso.back A H)

theorem diagonal (g : D.Good c B) (hc : c ≤ 1/2) (r : Bit) (a d : Fin K)
    {x y : Fin k → ℂ} (hx : weight x = 1) (hy : weight y = 1) :
    receipt r (ray x ⊗ₖ ray y) (aligned D a d) ≤
      (B^2 * (2/(k:ℝ))) • receipt r (both x y) (D.raw a * (D.O d).valᴴ) := by
  unfold receipt aligned
  split
  · subst d
    rw [Plan.raw,Matrix.mul_assoc,show (D.O a).val * (D.O a).valᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp (D.O a).property,
      Matrix.mul_one,back_scalar,fold_scale,mul_smul]
    refine (smul_le_smul_of_nonneg_left (diagonal_cost (g.left a) (g.right a) hc r hx hy)
      (sq_nonneg (‖D.t a‖))).trans ?_
    exact smul_le_smul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (g.cal.scalar a) 2)
      (smul_nonneg (by positivity) (fold_nonneg _ (back_pos _ (both_pos _ _))))
  rw [Iso.back,Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.zero_mul,
    show foldPair r (0 : CMatrix (Pair k)) = 0 by ext; simp [fold_entry]]
  exact smul_nonneg (by positivity) (fold_nonneg _ (back_pos _ (both_pos _ _)))

def chargeRate (k : ℕ) (B γ : ℝ) := γ * 2 * (B^2 * (2/(k:ℝ)))
def burn (k : ℕ) (B γ : ℝ) := γ * 2 * (B^2/(k:ℝ)^2)

theorem absorb (g : D.Good c B) (hc : c ≤ 1/2) (r : Bit) (a d : Fin K)
    {x y : Fin k → ℂ} (hx : weight x = 1) (hy : weight y = 1)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    γ • receipt r (ray x ⊗ₖ ray y) (D.C a * (D.O d).valᴴ) -
      chargeRate k B γ • receipt r (both x y) (D.raw a * (D.O d).valᴴ) ≤
      burn k B γ • (1 : CMatrix (Fin k)) := by
  have hb := fold_mono r (back_double (D.C a * (D.O d).valᴴ) (aligned D a d)
    ((ray_nonneg x).posSemidef.kronecker (ray_nonneg y).posSemidef).nonneg)
  rw [fold_scale,fold_add] at hb
  rw [sub_le_iff_le_add]
  refine (smul_le_smul_of_nonneg_left hb hγ).trans ?_
  rw [smul_smul,smul_add,chargeRate,burn,mul_smul (γ*2) (B^2/(k:ℝ)^2),mul_smul (γ*2) (B^2*(2/(k:ℝ)))]
  apply add_le_add
  · apply smul_le_smul_of_nonneg_left _ (by positivity)
    exact error_cost r (g.cal.product a d) hx hy
  · apply smul_le_smul_of_nonneg_left _ (by positivity)
    exact diagonal g hc r a d hx hy


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
