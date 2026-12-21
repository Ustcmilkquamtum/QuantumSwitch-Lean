import Accuracy.Optimal.Precision.Signed.PriceSpec
import Accuracy.Optimal.Precision.Signed.Product
import Accuracy.Optimal.Moments.Amplitude

/-! # The sign identity at operator level, with the reference untouched -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

open Parity

def flip (k : ℕ) (I : Finset (Fin q)) : CMatrix (Tape k q) := Matrix.diagonal (tint I)

theorem flip_iso (I : Finset (Fin q)) : (flip k I)ᴴ * flip k I = 1 := by
  ext u w
  by_cases h : u = w
  · subst w
    simp [flip,Matrix.mul_diagonal]
    exact tint_unit I u
  simp [flip,Matrix.mul_diagonal,h]

theorem flip_entry {T : Type} [Fintype T] [DecidableEq T] (I : Finset (Fin q))
    (A : CMatrix (Tape k q × T)) (u w : Tape k q × T) :
    Iso.back (flip k I ⊗ₖ (1 : CMatrix T)) A u w =
      (star (tint I u.1)*tint I w.1)*A u w := by
  have he : flip k I ⊗ₖ (1 : CMatrix T) =
      Matrix.diagonal (fun x : Tape k q × T => tint I x.1) := by
    ext ⟨a,x⟩ ⟨b,y⟩
    simp [flip,Matrix.diagonal_apply,Matrix.one_apply,ite_and,mul_ite]
    split_ifs <;> rfl
  have had (v : Tape k q × T → ℂ) : (Matrix.diagonal v)ᴴ = Matrix.diagonal (star v) := by
    ext x y; by_cases h : x = y <;> simp [h,eq_comm]
  rw [he,Iso.back,had,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [Pi.star_apply]
  ring

variable (I : Finset (Fin q)) {c e : Bit} (x : Fin k) (v : Fin k → ℂ)
    (hv : weight v = 1) (h : c ≠ e)

include h in
theorem selected_entry (i j : Fin k) (u w : Tape k q) :
    2 * (∑ s ∈ I, atSite s (mark c e x v i j)) u w =
      collectiveOp q (mark c e x v i j) u w +
      (star (tint I u)*tint I w)*collectiveOp q (mark c e x v i j) u w := by
  simpa only [sectionOp,totalMark,Matrix.kroneckerMap_apply,Matrix.one_apply_eq,mul_one]
    using section_entry (X := Register.of Unit) I x i j v h (u,()) (w,())

include h in
theorem split_mark :
    let A := signedMark q (fixedTarget c x v hv) c e
    (2:ℝ) • cutMark I c e x v = A + Iso.back (flip k I ⊗ₖ (1 : CMatrix (Fin k))) A := by
  intro A
  ext u w
  rw [Matrix.add_apply,flip_entry]
  simp only [A,cutMark,signedMark,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_ofNat,
    smul_eq_mul,Matrix.sum_apply,Matrix.kroneckerMap_apply,Matrix.single_apply,
    ite_and,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero,
    fixedTarget_unit c e x v hv h]
  have he := selected_entry I x v h u.2 w.2 u.1 w.1
  rw [Matrix.sum_apply] at he
  linear_combination (k:ℂ)⁻¹ * he


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
