import Accuracy.Optimal.Moments.Tracked

/-! # Exact intertwining of changes on the three factors -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

def perform (B : Matrix (Tape k n × Y) (Tape k n × X) ℂ) (f : FrameFn k n X) : FrameFn k n Y :=
  fun V => B *ᵥ f V

def memory (B : Matrix Y X ℂ) (f : FrameFn k n X) : FrameFn k n Y :=
  perform ((1 : CMatrix (Tape k n)) ⊗ₖ B) f

def recordAction (B : CMatrix (Tape k n)) (f : FrameFn k n X) : FrameFn k n X :=
  perform (B ⊗ₖ (1 : CMatrix X)) f

def derivative (i j : Data k) (f : FrameFn k n X) : FrameFn k n X :=
  fun V y => Haar.D i j (fun U => f U y) V

namespace Tracks
variable {f : FrameFn k n X} {v : Packed L k n X}

theorem output (h : Tracks a f v)
    (B : Matrix (Tape k n × Y) (Tape k n × X) ℂ) (R : Op (Cloud L k n) Y X)
    (he : ∀ i j, ((1 : CMatrix (L.Space (Data k))) ⊗ₖ B)
      (shuffle k n Y L i) (shuffle k n X L j) = R i j) :
    Tracks a (perform B f) (R *ᵥ v) := by
  obtain ⟨M,rfl,rfl⟩ := h
  refine ⟨M * Bᵀ,?_,?_⟩
  · funext V
    rw [perform,Layers.onFrame,Layers.onFrame,Layers.sample_output]
  funext i
  rw [coeff,coeff,Layers.pack_output,Function.comp_apply]
  exact (relabel_mul _ _ he _ _).symm

theorem memory (h : Tracks a f v) (B : Matrix Y X ℂ) :
    Tracks a (Moments.memory B f) (spect (Cloud L k n) B *ᵥ v) := by
  apply h.output
  rintro ⟨x,u,s⟩ ⟨y,w,t⟩
  by_cases h₁ : u = w <;> by_cases h₂ : s = t <;>
    simp [spect,shuffle,h₁,h₂]

theorem records (h : Tracks a f v) (B : CMatrix (Tape k n)) :
    Tracks a (recordAction B f) (liftOp X ((1 : CMatrix (L.Space (Data k))) ⊗ₖ B) *ᵥ v) := by
  apply h.output
  rintro ⟨x,u,s⟩ ⟨y,w,t⟩
  by_cases h₁ : u = w <;> by_cases h₂ : x = y <;>
    simp [liftOp,shuffle,h₁,h₂]

theorem frame (M : Matrix (L.Space (Data k)) (Tape k n × X) ℂ)
    (A : CMatrix (L.Space (Data k))) (hc : Commute (Layers.embed a) A) :
    coeff a (A * M) =
      liftOp X (A ⊗ₖ (1 : CMatrix (Tape k n))) *ᵥ coeff a M := by
  rw [coeff,Layers.pack_left _ _ _ hc,coeff]
  funext i
  refine relabel_mul _ _ ?_ _ i
  rintro ⟨x,u,s⟩ ⟨y,w,t⟩
  by_cases h₁ : s = t <;> by_cases h₂ : x = y <;>
    simp [liftOp,shuffle,h₁,h₂]

theorem deriv (h : Tracks a f v) (i j : Data k) :
    Tracks a (derivative i j f) (liftOp X
      ((L.rep (Data k)).unit i j ⊗ₖ (1 : CMatrix (Tape k n))) *ᵥ v) := by
  obtain ⟨M,rfl,rfl⟩ := h
  refine ⟨L.gen (Matrix.single i j 1) * M,?_,(frame M _ (Layers.embed_gen _ _)).symm⟩
  funext V y
  rw [derivative,Layers.onFrame_deriv]

end Tracks

end QuantumSwitch.Accuracy.Optimal.Moments
