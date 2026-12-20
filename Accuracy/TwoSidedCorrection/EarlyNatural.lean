import Accuracy.TwoSidedCorrection.EarlyFactor
import Accuracy.TwoSidedCorrection.PrivateNatural
import Accuracy.TwoSidedCorrection.PreparationNaturality

/-!
# Naturality of the entire normalized early gate

A rectangular matrix on the late spectators and on the inaccessible
early words commutes through the actual normalized preparation.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary Tracial
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {n L : ℕ} {T E D γ δ σ r : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype E] [Fintype D] [Fintype γ] [Fintype δ] [Fintype σ] [Fintype r]
  [DecidableEq E] [DecidableEq D] [DecidableEq γ] [DecidableEq δ] [DecidableEq σ] [DecidableEq r]

omit [Nonempty T] in
theorem early_factor_adj (L : ℕ) :
    ((earlyAverage n L T E γ)ᴴ).submatrix (joinTarget T (joinInput n T E γ))
      (joinTarget T (joinOutput n T E γ)) =
      (earlyAverage n L T Unit Unit)ᴴ ⊗ₖ (1 : Matrix (γ × Words n E) (γ × Words n E) ℂ) := by
  rw [← conjTranspose_submatrix, early_factor, conjTranspose_kronecker, conjTranspose_one]

theorem early_natural {χ : Matrix σ r ℂ} {H : Blocks T σ} {h μ b : ℝ}
    (m : ResourceMoments χ H h μ) (hb : MomentRate h μ (L : ℝ)⁻¹ b)
    (hs : gramCoefficient b * (L : ℝ)⁻¹ ^ 2 ≤ 1 / 2) (hL : 0 < L)
    (hn : n = earlyCount (Fintype.card T) L)
    {e : Matrix (δ × Early n T D) (γ × Early n T E) ℂ}
    (w : Matrix (δ × Words n D) (γ × Words n E) ℂ)
    (he : e = onRecord (joinInput n T E γ) (joinInput n T D δ) w) :
    preparation χ H (earlyAverage n L T D δ) * spectator T e =
      withPorts σ r (spectator T e) * preparation χ H (earlyAverage n L T E γ) := by
  subst e
  exact m.preparation_natural hb hs (earlyAverage_norm hL hn) (earlyAverage_norm hL hn)
    (record_natural (early_factor L) (early_factor L) w)
    (record_natural (early_factor_adj L) (early_factor_adj L) w)

end

end QuantumSwitch.Accuracy.TwoSided.Program
