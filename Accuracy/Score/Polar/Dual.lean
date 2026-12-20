import Accuracy.Score.Wirtinger.Ideal
import QIT.Symmetry.UnitaryTwirl

/-!
# Density-weighted score on the physical matrix

The sign comes from moving a derivative off the response. Multiplication
by the density is retained throughout, including where that density vanishes.
-/

open Matrix QIT
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I]

def scalarD (φ : CMatrix I → ℝ) (K V : CMatrix I) : ℂ :=
  ((fderiv ℝ φ K V : ℂ) - Complex.I * (fderiv ℝ φ K (Complex.I • V) : ℂ)) / 2

def dual (φ : CMatrix I → ℝ) (K : CMatrix I) : CMatrix I :=
  -(Fintype.card I : ℂ)⁻¹ • ∑ i, ∑ j,
    scalarD φ K (Wirtinger.lift K (center (Wirtinger.elementary i j))) •
      Wirtinger.elementary i j

end QuantumSwitch.Accuracy.Score.Polar
