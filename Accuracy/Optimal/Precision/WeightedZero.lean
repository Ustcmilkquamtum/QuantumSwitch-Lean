import Accuracy.Optimal.Precision.Weighted
import Accuracy.Optimal.Precision.Transfer

/-!
# Weighted cross terms

The matrix on the helper memory may couple arbitrary private basis
vectors. At each pair of such vectors it suffices to check the
one-record zero pullback before the comb is applied.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped MatrixOrder ComplexOrder Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 650000

variable {X Y M N L : Register}

def part (C : CMatrix (Env k K × M)) (m n : M) : CMatrix (Env k K) :=
  Matrix.of fun e f => C (e,m) (f,n)

def Silent (A : Box k K) (C : CMatrix (Env k K × M)) : Prop :=
  ∀ m n, innerStep (T := Device k K) A (changeRecord (part C m n) A) = 0

namespace Round

variable (P : Round (Device k K) X Y)

theorem firstCall_pull (A : Box k K) (C : CMatrix (Env k K)) :
    (∑ e, ∑ f, C e f • ((P.firstCall A e)ᴴ * P.firstCall A f)) =
      P.Uᴴ * ((innerStep (T := Device k K) A (changeRecord C A)) ⊗ₖ
        (1 : CMatrix P.R)) * P.U := by
  have he (e f : Env k K) :
      (P.firstCall A e)ᴴ * P.firstCall A f =
        P.Uᴴ * (((A e)ᴴ * A f) ⊗ₖ (1 : CMatrix P.R)) * P.U := by
    rw [firstCall,firstCall,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,Matrix.mul_assoc,← Matrix.mul_assoc
        ((A e)ᴴ ⊗ₖ (1 : CMatrix P.R)),← Matrix.mul_kronecker_mul,Matrix.one_mul,
      Matrix.mul_assoc]
  have hs (e f : Env k K) :
      C e f • ((P.firstCall A e)ᴴ * P.firstCall A f) =
        P.Uᴴ * (C e f • (((A e)ᴴ * A f) ⊗ₖ (1 : CMatrix P.R))) * P.U := by
    rw [he,Matrix.mul_smul,Matrix.smul_mul]
  simp only [hs,← Matrix.sum_mul,← Matrix.mul_sum]
  congr 2
  ext x y
  simp [innerStep,changeRecord,Matrix.sum_apply,Matrix.mul_sum,Finset.sum_mul,mul_assoc]

theorem firstCall_zero {A : Box k K} {C : CMatrix (Env k K × M)}
    (h : Silent A C) :
    Live.response (M := M) (Y := P.firstWire) (P.firstCall A) C = 0 := by
  ext ⟨x,m⟩ ⟨z,n⟩
  rw [Live.response_entry,Matrix.zero_apply]
  have he := P.firstCall_pull A (part C m n)
  rw [h m n,Matrix.zero_kronecker,Matrix.mul_zero,Matrix.zero_mul] at he
  simpa only [part,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.zero_apply] using congrArg (fun B => B x z) he

theorem interaction_zero {A B : Box k K} (hb : innerStep (T := Device k K) B B = 1)
    {I : ADevice k K M N} {J : BDevice k K N L}
    {U : CMatrix N} {V : CMatrix L} {R : CMatrix (Release k)}
    (hi : Silent A (Iso.back I (R ⊗ₖ U)))
    (hj : Iso.back J V = (1 : CMatrix (Env k K)) ⊗ₖ U) :
    Iso.back (P.interaction A B I J) (R ⊗ₖ ((1 : CMatrix Y) ⊗ₖ V)) = 0 := by
  rw [P.interaction_back A hb I hj]
  exact P.firstCall_zero hi

end Round

theorem silent_A [NeZero k] [NeZero K] (G : Geometry k) (O : Angles k K)
    (F : Frames k K) (C : CMatrix (Env k K × M)) {c e : Bit} (hc : c ≠ e)
    (h : ∀ m n, ∃ D : CMatrix (Pair k), part C m n = effective (G.Rᴴ * move c e D * G.R)) :
    Silent (boxA G O F) C := by
  intro m n
  obtain ⟨D,hD⟩ := h m n
  rw [hD]
  exact transfer_A_zero G O F hc D

end QuantumSwitch.Accuracy.Optimal.Precision
