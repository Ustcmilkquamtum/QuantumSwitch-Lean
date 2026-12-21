import Accuracy.Optimal.Moments.Finish

/-! # Linear operations on the live systems and released tape -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

omit [NeZero k]
theorem memory_add (B : Matrix Y X ℂ) (f g : FrameFn k n X) :
    memory B (f+g) = memory B f + memory B g := by
  funext V i
  simp only [memory,perform,Pi.add_apply,Matrix.mulVec_add]

theorem record_add (A : CMatrix (Tape k n)) (f g : FrameFn k n X) :
    recordAction A (f+g) = recordAction A f + recordAction A g := by
  funext V i
  simp only [recordAction,perform,Pi.add_apply,Matrix.mulVec_add]

theorem memory_sum {I : Type} (s : Finset I) (B : I → Matrix Y X ℂ) (f : FrameFn k n X) :
    memory (∑ i ∈ s, B i) f = ∑ i ∈ s, memory (B i) f := by
  funext V ⟨t,y⟩
  simp only [Finset.sum_apply,memory_at,Matrix.sum_mulVec]

theorem memory_mul (A : Matrix Z Y ℂ) (B : Matrix Y X ℂ) (f : FrameFn k n X) :
    memory (A*B) f = memory A (memory B f) := by
  funext V i
  simp only [memory,perform,Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,one_mul]

theorem record_mul (A B : CMatrix (Tape k n)) (f : FrameFn k n X) :
    recordAction (A*B) f = recordAction A (recordAction B f) := by
  funext V i
  simp only [recordAction,perform,Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,one_mul]

@[simp] theorem record_one (f : FrameFn k n X) : recordAction 1 f = f := by
  funext V i
  simp only [recordAction,perform,Matrix.one_kronecker_one,Matrix.one_mulVec]

theorem record_memory (A : CMatrix (Tape k n)) (B : Matrix Y X ℂ) (f : FrameFn k n X) :
    recordAction A (memory B f) = memory B (recordAction A f) := by
  funext V i
  simp only [recordAction,memory,perform,Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul]

end QuantumSwitch.Accuracy.Optimal.Moments
