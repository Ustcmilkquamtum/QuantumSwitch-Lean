import Accuracy.Optimal.Precision.Signed.Trace

/-! # Charging a projected product to both raw helper tests -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

def both (x y : Fin k → ℂ) : CMatrix (Pair k) :=
  ray x ⊗ₖ (1 : CMatrix (Fin k)) + (1 : CMatrix (Fin k)) ⊗ₖ ray y

theorem both_pos (x y : Fin k → ℂ) : 0 ≤ both x y :=
  add_nonneg ((ray_nonneg x).posSemidef.kronecker Matrix.PosSemidef.one).nonneg
    (Matrix.PosSemidef.one.kronecker (ray_nonneg y).posSemidef).nonneg

theorem add_back {T U : Type} [Fintype T] (A : Matrix T U ℂ) (P Q : CMatrix T) :
    Iso.back A (P+Q) = Iso.back A P + Iso.back A Q := by
  rw [Iso.back,Matrix.mul_add,Matrix.add_mul]; rfl

variable {P Q : CMatrix (Fin k)} {c : ℝ}

theorem diagonal_cost [NeZero k] (hp : FactorCut P c) (hq : FactorCut Q c)
    (hc : c ≤ 1/2) (r : Bit) {x y : Fin k → ℂ}
    (hx : weight x = 1) (hy : weight y = 1) :
    foldPair r (Iso.back (P ⊗ₖ Q) (ray x ⊗ₖ ray y)) ≤
      (2 / (k:ℝ)) • foldPair r (Iso.back (P ⊗ₖ Q) (both x y)) := by
  rw [both,add_back,fold_add,smul_add]
  have hr : r = 0 ∨ r = 1 := (show ∀ a : Bit, a = 0 ∨ a = 1 by decide) r
  rcases hr with rfl|rfl
  · refine le_add_of_nonneg_of_le (smul_nonneg (by positivity)
      (fold_nonneg _ (back_pos _ ((ray_nonneg _).posSemidef.kronecker
        Matrix.PosSemidef.one).nonneg))) ?_
    rw [Iso.back_kronecker,Iso.back_kronecker,back_id hp,
      fold_left (back_pos _ (ray_nonneg _)),fold_left (cut_project hp).nonneg,smul_smul]
    exact smul_le_smul_of_nonneg_right (cut_ratio hp hc hx) (back_pos _ (ray_nonneg _))
  · refine le_add_of_le_of_nonneg ?_ (smul_nonneg (by positivity)
      (fold_nonneg _ (back_pos _ (Matrix.PosSemidef.one.kronecker
        (ray_nonneg _).posSemidef).nonneg)))
    rw [Iso.back_kronecker,Iso.back_kronecker,back_id hq,
      fold_right (back_pos _ (ray_nonneg _)),fold_right (cut_project hq).nonneg,smul_smul]
    exact smul_le_smul_of_nonneg_right (cut_ratio hq hc hy) (back_pos _ (ray_nonneg _))

theorem back_scalar {T U : Type} [Fintype T] (A : Matrix T U ℂ) (z : ℂ)
    (H : CMatrix T) : Iso.back (z • A) H = ‖z‖^2 • Iso.back A H := by
  simp only [Iso.back,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← starRingEnd_apply,Complex.mul_conj,Complex.sq_norm,Complex.coe_smul]

theorem back_double {T U : Type} [Fintype T] [Fintype U] (A B : Matrix T U ℂ)
    {H : CMatrix T} (h : 0 ≤ H) :
    Iso.back A H ≤ (2:ℝ) • (Iso.back (A-B) H + Iso.back B H) := by
  rw [← sub_nonneg]
  convert back_pos (A-B-B) h using 1
  simp only [Iso.back,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,two_smul]
  abel


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
