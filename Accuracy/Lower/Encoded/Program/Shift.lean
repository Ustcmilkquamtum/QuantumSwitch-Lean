import Accuracy.Lower.Encoded.Program.Dissipator

/-!
# Removing the parallel part of the no-click Kraus operators
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {X R I : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
  [Fintype I] (K : I → CMatrix X) (b : I → ℂ) (u v : X × R → ℂ) (M : CMatrix (X × R))

def shift (i : I) : CMatrix X := b i • 1 - K i

def meanOp : CMatrix X := ∑ i, conj (b i) • K i

omit [DecidableEq X] in
theorem mean_apply :
    (meanOp K b ⊗ₖ (1 : CMatrix R)) *ᵥ u = ∑ i, conj (b i) • runVec K u i := by
  have he : meanOp K b ⊗ₖ (1 : CMatrix R) =
      ∑ i, conj (b i) • (K i ⊗ₖ (1 : CMatrix R)) := by
    ext i j
    simp only [meanOp,Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.sum_apply,
      Finset.sum_mul,smul_eq_mul,mul_assoc]
  rw [he,Matrix.sum_mulVec]
  simp only [runVec,Matrix.smul_mulVec]

omit [Fintype I] in
theorem shift_run (i : I) :
    runVec (shift K b) u i = b i • u - runVec K u i := by
  simp only [runVec,shift,tensor_delta,Matrix.smul_kronecker,Matrix.one_kronecker_one,
    Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]

theorem shift_test :
    Frame.test (shift K b) u v M =
      (weight b : ℂ) * overlap u (M *ᵥ v) + Frame.test K u v M -
      overlap ((meanOp K b ⊗ₖ (1 : CMatrix R)) *ᵥ u) (M *ᵥ v) -
      overlap u (M *ᵥ ((meanOp K b ⊗ₖ (1 : CMatrix R)) *ᵥ v)) := by
  rw [mean_apply,mean_apply,← overlap_self b]
  simp only [Frame.test,shift_run,Matrix.mulVec_sum,Matrix.mulVec_sub,Matrix.mulVec_smul,
    overlap_sum_left,overlap_sum_right,overlap_sub_left,overlap_sub_right,overlap_smul_left,
    overlap_smul_right,starRingEnd_self_apply]
  rw [show overlap b b = ∑ i, conj (b i) * b i from rfl,Finset.sum_mul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem shift_dissipator (h : (meanOp K b)ᴴ = meanOp K b) :
    dissipator (shift K b) u M = dissipator K u M := by
  let N := meanOp K b ⊗ₖ (1 : CMatrix R)
  have hn : Nᴴ = N := by rw [show N = meanOp K b ⊗ₖ (1 : CMatrix R) from rfl,
    Matrix.conjTranspose_kronecker,h,Matrix.conjTranspose_one]
  have he (x y : X × R → ℂ) : overlap x (N *ᵥ y) = overlap (N *ᵥ x) y := by
    rw [adjoint_pair,hn]
  rw [dissipator,dissipator,shift_test,shift_test,shift_test]
  simp only [Matrix.one_mulVec]
  rw [he u (M *ᵥ u),← he (Mᴴ *ᵥ u) u,← adjoint_pair,← adjoint_pair]
  ring

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
