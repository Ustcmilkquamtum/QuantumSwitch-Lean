import Accuracy.Optimal.Precision.Program.Box
import Accuracy.Optimal.Precision.Weighted

/-! # Contractivity of the weighted second query under an arbitrary comb -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

variable {X Y M N : Register}

def weighted (D : Env k K → Matrix Y X ℂ) (W : CMatrix (Env k K)) : CMatrix X :=
  ∑ e, ∑ f, W e f • ((D e)ᴴ * D f)

theorem response (D : Env k K → Matrix Y X ℂ) (W : CMatrix (Env k K)) (V : CMatrix M) :
    Live.response D (W ⊗ₖ V) = weighted D W ⊗ₖ V := by
  ext ⟨x,m⟩ ⟨z,n⟩
  rw [Live.response_entry]
  simp only [weighted,Matrix.kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem process_le {D : Env k K → Matrix Y X ℂ} {W : CMatrix (Env k K)} {I : Matrix N (Env k K × M) ℂ}
    {A : CMatrix M} {B : CMatrix N} (h : weighted D W ≤ 1) (ha : 0 ≤ A)
    (hi : Iso.back I B ≤ W ⊗ₖ A) :
    Iso.back (Live.process D I) ((1 : CMatrix Y) ⊗ₖ B) ≤ (1 : CMatrix X) ⊗ₖ A := by
  rw [Live.process_back]
  apply (Live.response_mono D hi).trans
  rw [response]
  exact Iso.right_mono h ha

variable (P : Round (Device k K) X Y)

theorem secondCall_pull (A : Box k K) (W : CMatrix (Env k K)) :
    weighted (X := P.firstWire) (P.secondCall A) W =
      Iso.back P.V ((innerStep (T := Device k K) A (changeRecord W A)) ⊗ₖ
        (1 : CMatrix P.S)) := by
  have he (e f : Env k K) :
      (P.secondCall A e)ᴴ * P.secondCall A f =
        P.Vᴴ * (((A e)ᴴ * A f) ⊗ₖ (1 : CMatrix P.S)) * P.V := by
    rw [Round.secondCall,Round.secondCall,Iso.pull_chain P.isoD,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,Matrix.mul_assoc,← Matrix.mul_assoc
        ((A e)ᴴ ⊗ₖ (1 : CMatrix P.S)),← Matrix.mul_kronecker_mul,Matrix.one_mul,
      Matrix.mul_assoc]
  have hs (e f : Env k K) :
      W e f • ((P.secondCall A e)ᴴ * P.secondCall A f) =
        P.Vᴴ * (W e f • (((A e)ᴴ * A f) ⊗ₖ (1 : CMatrix P.S))) * P.V := by
    rw [he,Matrix.mul_smul,Matrix.smul_mul]
  simp only [weighted,Iso.back,hs,← Matrix.sum_mul,← Matrix.mul_sum]
  congr 2
  ext x y
  simp [innerStep,changeRecord,Matrix.sum_apply,Matrix.mul_sum,Finset.sum_mul,mul_assoc]

theorem secondCall_le [NeZero k] [NeZero K] (F : Frames k K)
    (g : Bit) (hw : lengthSq w = 1) :
    weighted (X := P.firstWire)
      (P.secondCall (freshBox F (F.U.val * groupShift g w (1/13)))) (guard K g w) ≤ 1 := by
  rw [secondCall_pull]
  have h := Iso.back_mono P.V (Iso.right_mono (box_bound F g hw)
    (zero_le_one : (0 : CMatrix P.S) ≤ 1))
  rw [Matrix.one_kronecker_one,Iso.back_one P.isoV] at h
  exact h


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
