import Accuracy.Optimal.Precision.BellPrice.External

/-! # Tensor products in the price decomposition of the evidence register -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Shared.ColumnSite

variable [NeZero k] [NeZero K]

namespace Setting

variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

def pairOp (M : CMatrix (S.Outside C a)) (N : CMatrix (Tape k q × Fin k)) :
    CMatrix (S.Evidence C a) :=
  Iso.perm (M ⊗ₖ N) (S.splitPrice C a) (S.splitPrice C a)

theorem pairOp_mul (M M' : CMatrix (S.Outside C a)) (N N' : CMatrix (Tape k q × Fin k)) :
    S.pairOp C a M N * S.pairOp C a M' N' = S.pairOp C a (M*M') (N*N') := by
  rw [pairOp,pairOp,Iso.perm_mul,← Matrix.mul_kronecker_mul,pairOp]

theorem pairOp_star (M : CMatrix (S.Outside C a)) (N : CMatrix (Tape k q × Fin k)) :
    (S.pairOp C a M N)ᴴ = S.pairOp C a Mᴴ Nᴴ := by
  rw [pairOp,pairOp,← Matrix.conjTranspose_kronecker]
  rfl

theorem pairOp_sum_left {I : Type} (s : Finset I) (M : I → CMatrix (S.Outside C a))
    (N : CMatrix (Tape k q × Fin k)) :
    S.pairOp C a (∑ i ∈ s, M i) N = ∑ i ∈ s, S.pairOp C a (M i) N := by
  ext u v
  simp only [pairOp,Iso.perm,Matrix.of_apply,Matrix.kroneckerMap_apply,
    Matrix.sum_apply,Finset.sum_mul]

theorem pairOp_sum_right {I : Type} (s : Finset I) (M : CMatrix (S.Outside C a))
    (N : I → CMatrix (Tape k q × Fin k)) :
    S.pairOp C a M (∑ i ∈ s, N i) = ∑ i ∈ s, S.pairOp C a M (N i) := by
  ext u v
  simp only [pairOp,Iso.perm,Matrix.of_apply,Matrix.kroneckerMap_apply,
    Matrix.sum_apply,Finset.mul_sum]

theorem pairOp_scale (M : CMatrix (S.Outside C a)) (z : ℂ) (N : CMatrix (Tape k q × Fin k)) :
    S.pairOp C a M (z • N) = z • S.pairOp C a M N := by
  ext u v
  simp only [pairOp,Iso.perm,Matrix.of_apply,Matrix.kroneckerMap_apply,
    Matrix.smul_apply,smul_eq_mul]
  exact mul_left_comm _ _ _

theorem pairOp_mono {M M' : CMatrix (S.Outside C a)} {N N' : CMatrix (Tape k q × Fin k)}
    (hM : 0 ≤ M) (hM' : M ≤ M') (hN : 0 ≤ N') (hN' : N ≤ N') :
    S.pairOp C a M N ≤ S.pairOp C a M' N' :=
  Iso.perm_mono _ ((Iso.left_mono hM hN').trans (Iso.right_mono hM' hN))

theorem liftPrice_pair (P : CMatrix (Tape k q)) :
    Double.liftPrice S C a P = S.pairOp C a 1 (P ⊗ₖ (1 : CMatrix (Fin k))) := by
  ext u v
  simp only [Double.liftPrice,pairOp,Iso.perm,Matrix.of_apply,Matrix.kroneckerMap_apply,
    dropTape,splitPrice,Equiv.coe_fn_mk,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> first | simp_all only [one_mul,zero_mul,mul_one,mul_zero] <;> grind

theorem spread_gram (J : Readout k (S.Outside C a)) (z : J.labels) :
    (S.observe C a (J.spread (S.refSplit C a)) z)ᴴ * S.observe C a (J.spread (S.refSplit C a)) z =
      S.pairOp C a ((J.K z)ᴴ * J.K z) 1 := by
  ext u v
  rw [observe_gram]
  change _ * ((J.extendK (S.refSplit C a) z)ᴴ * J.extendK (S.refSplit C a) z) _ _ = _
  rw [Readout.extendK_gram]
  simp only [Iso.perm,Matrix.of_apply,Matrix.kroneckerMap_apply,pairOp,dropTape,
    splitPrice,refSplit,Equiv.coe_fn_mk,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> grind

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
