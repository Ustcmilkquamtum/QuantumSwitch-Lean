import Accuracy.Optimal.Precision.Signed.Split
import Accuracy.Optimal.Precision.Signed.Density

/-! # A single positive price for any subset of A slots -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable {T : Type} [Fintype T] [DecidableEq T]

theorem square_add (A B : CMatrix T) :
    (A+B)ᴴ * (A+B) ≤ (2:ℝ) • (Aᴴ * A + Bᴴ * B) := by
  simpa only [add_sub_cancel_right,Iso.back_identity] using
    back_double (A+B) B (zero_le_one (α := CMatrix T))

theorem half_square {A B H : CMatrix T} (h : (2:ℝ) • H = A+B) :
    Hᴴ * H ≤ Aᴴ * A + Bᴴ * B := by
  have hh := square_add A B
  rw [← h,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul] at hh
  have he := smul_le_smul_of_nonneg_left hh (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [smul_smul,smul_smul (1/2:ℝ),show (1/2:ℝ)*2 = 1 by norm_num,one_smul,one_smul] at he
  exact (le_smul_of_one_le_left (Matrix.posSemidef_conjTranspose_mul_self H).nonneg
    (by norm_num : (1:ℝ) ≤ 2)).trans he

theorem square_back (A : CMatrix T) {U : CMatrix T} (hu : Uᴴ * U = 1) :
    (Iso.back U A)ᴴ * (Iso.back U A) = Iso.back U (Aᴴ * A) := by
  have hv : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  simp only [Iso.back,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ,hv,Matrix.one_mul]

def priceOn (P : CMatrix (Tape k q)) (I : Finset (Fin q)) := P + Iso.back (flip k I) P

theorem price_nonneg {P : CMatrix (Tape k q)} (hp : 0 ≤ P) (I : Finset (Fin q)) :
    0 ≤ priceOn P I := add_nonneg hp (back_pos _ hp)

theorem dominate {P : CMatrix (Tape k q)} {c e : Bit} (h : c ≠ e)
    (hp : ∀ a : Axes k, (signedMark q a c e)ᴴ * signedMark q a c e ≤
      P ⊗ₖ (1 : CMatrix (Fin k))) (I : Finset (Fin q)) (x : Fin k) (v : Fin k → ℂ)
    (hv : weight v = 1) :
    (cutMark I c e x v)ᴴ * cutMark I c e x v ≤ priceOn P I ⊗ₖ (1 : CMatrix (Fin k)) := by
  have he : (flip k I ⊗ₖ (1 : CMatrix (Fin k)))ᴴ * (flip k I ⊗ₖ (1 : CMatrix (Fin k))) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,flip_iso,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [priceOn,Matrix.add_kronecker]
  refine (half_square (split_mark I x v hv h)).trans (add_le_add (hp _) ?_)
  rw [square_back _ he]
  refine (Iso.back_mono _ (hp _)).trans_eq ?_
  rw [Iso.back_kronecker,Iso.back_one (by simp)]


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
