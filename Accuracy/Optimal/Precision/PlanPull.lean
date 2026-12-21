import Accuracy.Optimal.Precision.PlanWeight

/-!
# Mixed pullbacks of a real slot

The transcript is retained in full at each boundary, so the same
calculation applies when the entering vector already contains changes.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript

namespace Live

variable {M N X Y : Register} {E : Type} [Fintype E]

theorem process_gram [DecidableEq E] (D D' : E → Matrix Y X ℂ) {I : Matrix N (E × M) ℂ}
    (hi : Iᴴ * I = 1) :
    (process D I)ᴴ * process D' I =
      (∑ e, (D e)ᴴ * D' e) ⊗ₖ (1 : CMatrix M) := by
  rw [process_before,process_before,Iso.pull_chain (Iso.left Y hi),
    before,before,Iso.perm_gram,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Iso.expose_gram,Matrix.one_mul]
  rfl

theorem op_gram {A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [Fintype Y]
    (P : Matrix A X ℂ) (Q : Matrix Y A ℂ) (hq : Qᴴ * Q = 1)
    (D D' : E → CMatrix A) :
    ∑ e, (Q * (D e * P))ᴴ * (Q * (D' e * P)) =
      Pᴴ * (∑ e, (D e)ᴴ * D' e) * P := by
  simp only [Iso.pull_chain hq]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,
    Matrix.sum_mul,Matrix.mul_sum]

theorem right_gram {A : Type} [Fintype A] (D D' : E → CMatrix A) (R : Register) :
    (∑ e, (D e ⊗ₖ (1 : CMatrix R))ᴴ * (D' e ⊗ₖ (1 : CMatrix R))) =
      (∑ e, (D e)ᴴ * D' e) ⊗ₖ (1 : CMatrix R) := by
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  ext x y
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]

end Live

namespace Transcript

variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T]
    {X Y M N : Register}

theorem rollout_gram (e : T ≃ S × Release k)
    (D D' : Env k K → Matrix Y X ℂ) {I : ADevice k K M N} (hi : Iᴴ * I = 1) :
    (rollout e D I)ᴴ * rollout e D' I =
      (1 : CMatrix S) ⊗ₖ ((∑ i, (D i)ᴴ * D' i) ⊗ₖ (1 : CMatrix M)) := by
  rw [rollout,rollout,Iso.perm_gram,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Live.process_gram (N := Register.of (Release k × N)) _ _ hi]
  rfl

end Transcript

namespace Round

variable {X Y : Register} (P : Round (Device k K) X Y)

theorem gram_first (A D : Box k K) :
    ∑ e, (P.firstCall A e)ᴴ * P.firstCall D e =
      P.Uᴴ * (mixed A D ⊗ₖ (1 : CMatrix P.R)) * P.U := by
  have h := Live.op_gram P.U (1 : CMatrix P.firstWire) (by simp)
      (fun e => A e ⊗ₖ (1 : CMatrix P.R)) (fun e => D e ⊗ₖ (1 : CMatrix P.R))
  simp only [Matrix.one_mul,Live.right_gram] at h
  exact h

theorem gram_second (A D : Box k K) :
    ∑ e, (P.secondCall A e)ᴴ * P.secondCall D e =
      P.Vᴴ * (mixed A D ⊗ₖ (1 : CMatrix P.S)) * P.V := by
  have h := Live.op_gram P.V P.D P.isoD (fun e => A e ⊗ₖ (1 : CMatrix P.S))
      (fun e => D e ⊗ₖ (1 : CMatrix P.S))
  rw [Live.right_gram] at h
  exact h

end Round

end QuantumSwitch.Accuracy.Optimal.Precision
