import Accuracy.Optimal.Precision.ShowB

/-! # Pairing and summing the source blocks before measurement -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

theorem source_blocks {X : Type} [Fintype X] (F : Fin k → Fin k → CMatrix X)
    (B : CMatrix (Fin k × X))
    (h : ∀ i j x y, B (i,x) (j,y) = F i j x y)
    (f : Fin k → X → ℂ) :
    Moments.energy B (Function.uncurry f) = ∑ i, ∑ j, (overlap (f i) (F i j *ᵥ f j)).re := by
  simp only [Moments.energy,overlap,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Function.uncurry_apply_pair,h,Finset.mul_sum,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

open Shared Shared.ColumnSite
namespace Setting
variable [NeZero k] [NeZero K] (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

theorem addTape_sum {I : Type} (t : Finset I) (M : I → CMatrix (Fin k × S.Rest C a)) :
    S.addTape C a (∑ i ∈ t, M i) = ∑ i ∈ t, S.addTape C a (M i) := by
  ext
  simp only [addTape,Matrix.submatrix_apply,join3_entry,Matrix.sum_apply,Finset.sum_mul]

theorem addTape_scale (r : ℝ) (M : CMatrix (Fin k × S.Rest C a)) :
    S.addTape C a (r • M) = r • S.addTape C a M := by
  ext
  simp only [addTape,Matrix.submatrix_apply,join3_entry,Matrix.smul_apply,smul_mul_assoc]

theorem bill_Bline (b : Bit) (T : Finset (Fin q)) (v : Fin k → S.Evidence C a → ℂ) :
    Moments.energy (S.addTape C a (∑ t ∈ T, Blank.test (S.showB C a) b t)) (Function.uncurry v) =
      ∑ t ∈ T, ∑ y, ∑ z, (overlap (v y) (S.Bline C a b t y z *ᵥ v z)).re := by
  rw [addTape_sum,energy_sum]
  exact Finset.sum_congr rfl fun t _ =>
    source_blocks _ _ (S.addTape_B C a b t) v

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
