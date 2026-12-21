import Accuracy.Optimal.Precision.SectionBill

/-! # Absorbing the final frame-independent map outside a partial sum -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
variable {X Y : Register} {c e : Bit}
namespace Readout
open Parity
variable (J : Readout k X) (I : Finset (Fin q))

theorem section_pre (M : Matrix X Y ℂ) (c e : Bit) (x : Fin k) (v : Fin k → ℂ)
    (i j : Fin k) (u : Tape k q × Y → ℂ) :
    sectionOp I X c e x v i j *ᵥ (((1 : CMatrix (Tape k q)) ⊗ₖ M) *ᵥ u) =
      ((1 : CMatrix (Tape k q)) ⊗ₖ M) *ᵥ (sectionOp I Y c e x v i j *ᵥ u) := by
  simp only [sectionOp,Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]

theorem subBlock_pre (M : Matrix X Y ℂ) (hM : Bound 1 M) (c e : Bit)
    (u : Tape k q × Y → ℂ) :
    J.subBlock I c e (((1 : CMatrix (Tape k q)) ⊗ₖ M) *ᵥ u) =
      (J.pre M hM).subBlock I c e u := by
  simp only [subBlock,section_pre,apply_pre]

theorem subWord_pre [NeZero k] (M : Matrix X Y ℂ) (hM : Bound 1 M) (c e : Bit)
    {f : Basis k → Tape k q × Y → ℂ} (hf : ∀ y, Haar.Regular (fun V => f V y)) :
    J.subWord I c e (fun V => ((1 : CMatrix (Tape k q)) ⊗ₖ M) *ᵥ f V) =
      (J.pre M hM).subWord I c e f := by
  simp only [subWord,subBill,d_mul _ hf,section_pre,apply_pre,Matrix.mulVec_sum]

end Readout

end QuantumSwitch.Accuracy.Optimal.Precision
