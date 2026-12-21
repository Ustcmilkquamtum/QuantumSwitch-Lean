import Accuracy.Optimal.Moments.Wave

/-! # The interferometer before reinstalling the visible frame -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

namespace Slot
variable (S : Slot k X Y) (u : Axes k)
abbrev InputFn (n : ℕ) := FrameFn k n S.FrontReg

def oldNew (c e : Bit) (f : S.InputFn n) : S.InputFn n :=
  ∑ i, ∑ j, memory (S.visible c e i j) (recordAction ((u.rep n).unit (c,i) (e,j)) f)

def newOld (c e : Bit) (f : S.InputFn n) : S.InputFn n :=
  ∑ i, ∑ j, memory (u.markStep S.Wire c e i j) (derivative (c,i) (e,j) f)

def freshBoth (c e : Bit) (f : S.InputFn n) : S.InputFn n := memory (S.bell u c e) f

def pairExtend (c e : Bit) (f : S.InputFn n) : S.InputFn n :=
  wave u c e f + (S.oldNew u c e f + (S.newOld u c e f + S.freshBoth u c e f))

def advanceOp (c e : Bit) (z : ℂ) (f : S.InputFn n) : S.InputFn n :=
  z • S.pairExtend u c e f + conj z • S.pairExtend u e c f

variable {S} {f : S.InputFn n} {v : Packed L k n S.FrontReg}

theorem track_oldNew (h : Tracks a f v) (c e : Bit) :
    Tracks a (S.oldNew u c e f) (S.crossD (mix u L n) c e *ᵥ v) := by
  rw [oldNew,crossD,link]
  apply Tracks.mat_sum
  intro i
  apply Tracks.mat_sum
  intro j
  have he := (h.records ((u.rep n).unit (c,i) (e,j))).memory (Y := S.FrontReg)
    (S.visible c e i j)
  rw [Matrix.mulVec_mulVec,spect,liftOp,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul] at he
  exact he

theorem track_newOld (h : Tracks a f v) (c e : Bit) :
    Tracks a (S.newOld u c e f) (S.crossC u (mix u L n) c e *ᵥ v) := by
  rw [newOld,crossC,link]
  apply Tracks.mat_sum
  intro i
  apply Tracks.mat_sum
  intro j
  have he := (h.deriv (c,i) (e,j)).memory (Y := S.FrontReg) (u.markStep S.Wire c e i j)
  rw [Matrix.mulVec_mulVec,spect,liftOp,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul] at he
  exact he

theorem track_pair (h : Tracks a f v) (c e : Bit) :
    let C := mix u L n
    Tracks a (S.pairExtend u c e f)
      ((liftOp S.FrontReg (C.paired c e) +
        (S.crossD C c e + (S.crossC u C c e + S.localTerm u c e))) *ᵥ v) := by
  dsimp only
  simp only [Matrix.add_mulVec]
  exact (h.wave u c e).add ((track_oldNew u h c e).add ((track_newOld u h c e).add
    (h.memory (Y := S.FrontReg) (S.bell u c e))))

theorem track_advance (h : Tracks a f v) (c e : Bit) (z : ℂ) :
    Tracks a (S.advanceOp u c e z f) (S.nextOp u (mix u L n) c e z *ᵥ v) := by
  have ht := (track_pair u h c e).mat_both (track_pair u h e c) z
  rw [advanceOp,nextOp,oldMarks,newMark,newBoth,Couple.balanced,both,both,both]
  convert ht using 2
  rw [liftOp,Matrix.kronecker_add,Matrix.kronecker_smul,Matrix.kronecker_smul]
  simp only [smul_add,liftOp]
  abel

end Slot

end QuantumSwitch.Accuracy.Optimal.Moments
