import Accuracy.Optimal.Moments.Joint
import Accuracy.Optimal.Moments.Targets

/-! # Haar coefficients in spectator-first order -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

abbrev Cloud (L : Layers) (k n : ℕ) := L.Space (Data k) × Tape k n
abbrev FrameFn (k n : ℕ) (X : Register) := Basis k → Tape k n × X → ℂ
abbrev Packed (L : Layers) (k n : ℕ) (X : Register) := X × Cloud L k n → ℂ

def mix (u : Axes k) (L : Layers) (n : ℕ) := joint u n (L.rep (Data k))

def shuffle (k n : ℕ) (X : Register) (L : Layers) :
    X × Cloud L k n ≃ L.Space (Data k) × (Tape k n × X) :=
  ⟨fun i => (i.2.1,i.2.2,i.1),fun i => (i.2.2,i.1,i.2.1),fun _ => rfl,fun _ => rfl⟩

def coeff (a : L.Rows (Data k)) (M : Matrix (L.Space (Data k)) (Tape k n × X) ℂ) :
    Packed L k n X := Layers.pack a M ∘ shuffle k n X L

def Tracks (a : L.Rows (Data k)) (f : FrameFn k n X) (v : Packed L k n X) :=
  ∃ M : Matrix (L.Space (Data k)) (Tape k n × X) ℂ, f = Layers.onFrame a M ∧ v = coeff a M

def sizeField (f : FrameFn k n X) :=
  ∫ V, weight (f V) ∂unitaryHaarMeasure

namespace Tracks
variable {f g : FrameFn k n X} {v w : Packed L k n X}

theorem size (h : Tracks a f v) : sizeField f = weight v := by
  obtain ⟨M,rfl,rfl⟩ := h
  rw [sizeField,coeff,← Layers.pack_weight]
  exact (weight_reindex (shuffle k n X L) _).symm

theorem regular (h : Tracks a f v) (i : Tape k n × X) :
    Haar.Regular (fun V => f V i) := by
  obtain ⟨M,rfl,_⟩ := h
  exact Layers.onFrame_regular _ _ _

theorem add (h : Tracks a f v) (hg : Tracks a g w) : Tracks a (f+g) (v+w) := by
  obtain ⟨M,rfl,rfl⟩ := h
  obtain ⟨N,rfl,rfl⟩ := hg
  refine ⟨M+N,?_,?_⟩
  · funext V i
    simp only [Layers.onFrame,Layers.sample,Matrix.mul_add,Matrix.add_apply,Pi.add_apply]
  funext i
  simp only [coeff,Function.comp_apply,Layers.pack,Matrix.mul_add,Matrix.add_apply,Pi.add_apply]

theorem scale (h : Tracks a f v) (z : ℂ) : Tracks a (z • f) (z • v) := by
  obtain ⟨M,rfl,rfl⟩ := h
  refine ⟨z • M,?_,?_⟩
  · funext V i
    simp only [Layers.onFrame,Layers.sample,Matrix.mul_smul,Matrix.smul_apply,Pi.smul_apply]
  funext i
  simp only [coeff,Function.comp_apply,Layers.pack,Matrix.mul_smul,Matrix.smul_apply,Pi.smul_apply]

theorem sum {I : Type} (s : Finset I) {f : I → FrameFn k n X} {v : I → Packed L k n X}
    (h : ∀ i, Tracks a (f i) (v i)) : Tracks a (∑ i ∈ s, f i) (∑ i ∈ s, v i) := by
  choose M hf hv using h
  refine ⟨∑ i ∈ s, M i,?_,?_⟩
  · funext V i
    simp only [hf,Finset.sum_apply,Layers.onFrame,Layers.sample,Matrix.mul_sum,Matrix.sum_apply]
  funext i
  simp only [hv,Finset.sum_apply,coeff,Function.comp_apply,Layers.pack,Matrix.mul_sum,Matrix.sum_apply]

end Tracks

end QuantumSwitch.Accuracy.Optimal.Moments
