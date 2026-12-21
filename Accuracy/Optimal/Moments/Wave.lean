import Accuracy.Optimal.Moments.TrackOps
import Accuracy.Optimal.Moments.Paying

/-! # Words of the record and derivative transfers -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

def wave (u : Axes k) (c e : Bit) (f : FrameFn k n X) : FrameFn k n X :=
  ∑ i, ∑ j, recordAction ((u.rep n).unit (c,i) (e,j)) (derivative (c,i) (e,j) f)

def signal (u : Axes k) (c e : Bit) (z : ℂ) (f : FrameFn k n X) : FrameFn k n X :=
  z • wave u c e f + conj z • wave u e c f

def waveCost (u : Axes k) (c e : Bit) (z : ℂ) (m : ℕ) (f : FrameFn k n X) :=
  sizeField ((signal u c e z)^[m] f)

def quality (u : Axes k) (c e : Bit) (z : ℂ) (m : ℕ) (f : FrameFn k n X) :=
  potentialValue (waveCost u c e z m f) (sizeField f)

namespace Tracks
variable {f : FrameFn k n X} {v : Packed L k n X}

theorem mat_sum {I : Type} (s : Finset I) {f : I → FrameFn k n X}
    {T : I → Op (Cloud L k n) X X}
    (h : ∀ i, Tracks a (f i) (T i *ᵥ v)) :
    Tracks a (∑ i ∈ s, f i) ((∑ i ∈ s, T i) *ᵥ v) := by
  rw [Matrix.sum_mulVec]
  exact Tracks.sum s h

theorem mat_both {g : FrameFn k n X} {T R : Op (Cloud L k n) X X}
    (h : Tracks a f (T *ᵥ v)) (hg : Tracks a g (R *ᵥ v)) (z : ℂ) :
    Tracks a (z • f + conj z • g) ((z • T + conj z • R) *ᵥ v) := by
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
  exact (h.scale z).add (hg.scale (conj z))

theorem wave (h : Tracks a f v) (u : Axes k) (c e : Bit) :
    Tracks a (Moments.wave u c e f) (liftOp X ((mix u L n).paired c e) *ᵥ v) := by
  rw [Moments.wave,Couple.paired,lift_sum]
  apply mat_sum
  intro i
  rw [lift_sum]
  apply mat_sum
  intro j
  rw [lift_mul,← Matrix.mulVec_mulVec]
  exact (h.deriv _ _).records _

theorem signal (h : Tracks a f v) (u : Axes k) (c e : Bit) (z : ℂ) :
    Tracks a (Moments.signal u c e z f)
      (liftOp X ((mix u L n).balanced c e z) *ᵥ v) := by
  rw [Couple.balanced,liftOp,Matrix.kronecker_add,Matrix.kronecker_smul,Matrix.kronecker_smul]
  exact (h.wave u c e).mat_both (h.wave u e c) z

theorem power (h : Tracks a f v) {P : CMatrix (X × Cloud L k n)}
    {G : FrameFn k n X → FrameFn k n X}
    (hg : ∀ {f w}, Tracks a f w → Tracks a (G f) (P *ᵥ w)) (m : ℕ) :
    Tracks a (G^[m] f) (P^m *ᵥ v) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply',pow_succ',← Matrix.mulVec_mulVec]
    exact hg ih

theorem quality (h : Tracks a f v) (u : Axes k) (c e : Bit) (z : ℂ) (m : ℕ) :
    Moments.quality u c e z m f = balanceValue (liftOp X ((mix u L n).balanced c e z)) m v := by
  have he := h.power (P := liftOp X ((mix u L n).balanced c e z))
    (G := Moments.signal u c e z) (fun {_ _} g => g.signal u c e z) m
  rw [Moments.quality,waveCost,he.size,h.size,balanceValue,even_energy]
  rw [lift_adj,Couple.balanced_adj]

end Tracks

end QuantumSwitch.Accuracy.Optimal.Moments
