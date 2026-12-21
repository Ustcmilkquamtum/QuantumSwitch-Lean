import Accuracy.Optimal.Precision.Signed.Dominate

/-! # Billing the two signs before any final observation -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable {X : Type} [Fintype X] [DecidableEq X] (f : Tape k q × X → ℂ)
    (P : CMatrix (Tape k q)) (I : Finset (Fin q))

omit [DecidableEq X] [Fintype X] in
theorem uncolored :
    Parity.color Finset.univ f = f := by
  funext x
  have h (i : Fin q) (u : Release k) : Parity.phase Finset.univ i u = 1 := by
    cases u <;> simp [Parity.phase,Parity.sign]
  simp [Parity.color,Parity.tint,h]

theorem flip_color :
    (flip k I ⊗ₖ (1 : CMatrix X)) *ᵥ f = Parity.color I f := by
  funext x
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,flip,Matrix.diagonal_apply,
    Matrix.one_apply,ite_mul,mul_ite,Parity.color]

theorem trace_weight : (density f * (Pᴴ * P)).trace.re =
    weight ((P ⊗ₖ (1 : CMatrix X)) *ᵥ f) := by
  rw [density_test,← energy_gram,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one,Matrix.one_mul]

theorem recolored :
    weight ((Iso.back (flip k I) P ⊗ₖ (1 : CMatrix X)) *ᵥ f) =
      weight ((P ⊗ₖ (1 : CMatrix X)) *ᵥ Parity.color I f) := by
  have he : Iso.back (flip k I) P ⊗ₖ (1 : CMatrix X) =
      Iso.back (flip k I ⊗ₖ (1 : CMatrix X)) (P ⊗ₖ (1 : CMatrix X)) := by
    rw [Iso.back_kronecker,Iso.back_one (by simp)]
  have hu : (flip k I ⊗ₖ (1 : CMatrix X))ᴴ * (flip k I ⊗ₖ (1 : CMatrix X)) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,flip_iso,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [he,Iso.back,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,flip_color]
  apply iso_weight
  rw [Matrix.conjTranspose_conjTranspose,mul_eq_one_comm.mpr hu]

theorem bill_price {B : ℝ}
    (h : ∀ J : Finset (Fin q), (density (Parity.color J f) * (Pᴴ * P)).trace.re ≤ B) :
    weight ((priceOn P I ⊗ₖ (1 : CMatrix X)) *ᵥ f) ≤ 4*B := by
  have h₀ := h Finset.univ
  have h₁ := h I
  rw [uncolored,trace_weight] at h₀
  rw [trace_weight] at h₁
  rw [priceOn,Matrix.add_kronecker,Matrix.add_mulVec]
  refine (weight_add_le _ _).trans ?_
  rw [recolored]
  linarith only [h₀,h₁]


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
