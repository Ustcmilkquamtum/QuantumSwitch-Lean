import Accuracy.Score.Wirtinger.Direction
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Splitting a matrix into its two Hermitian coordinates -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexStarModule
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

abbrev Herm (I : Type) := selfAdjoint (CMatrix I)

variable {I : Type} [Fintype I] [DecidableEq I]

def matrixSplit (I : Type) [Fintype I] [DecidableEq I] :
    CMatrix I ≃ₗ[ℝ] (Herm I × Herm I) where
  toLinearMap := realPart.prod imaginaryPart
  invFun X := X.1.val + Complex.I • X.2.val
  left_inv := realPart_add_I_smul_imaginaryPart
  right_inv := by
    rintro ⟨H,G⟩
    change (ℜ ((H : CMatrix I) + Complex.I • (G : CMatrix I)),
      ℑ ((H : CMatrix I) + Complex.I • (G : CMatrix I))) = (H,G)
    simp

scoped instance : FiniteDimensional ℝ (Herm I) :=
  FiniteDimensional.of_surjective realPart realPart_surjective

scoped instance : MeasurableSpace (Herm I) := borel (Herm I)
scoped instance : BorelSpace (Herm I) := ⟨rfl⟩
scoped instance : ProperSpace (Herm I) := FiniteDimensional.proper ℝ _

def gram (K : CMatrix I) : Herm I :=
  ⟨Kᴴ * K, show (Kᴴ * K)ᴴ = _ by simp⟩

theorem gram_continuous (I : Type) [Fintype I] [DecidableEq I] :
    Continuous (gram (I := I)) :=
  Continuous.subtype_mk (continuous_id.matrix_conjTranspose.mul continuous_id) _

end QuantumSwitch.Accuracy.Score.Polar
