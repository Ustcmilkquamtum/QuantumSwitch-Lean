import Accuracy.Optimal.Program.Observation

/-! # One polynomial measurement for the entire prefix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k : ℕ} [NeZero k] {J : Type} {X : J → Type} [∀ z, Fintype (X z)]
/-- A single set of degrees and rows is used on the whole polynomial
space. The matrices M are the slices of the input, indexed by output
labels. The measurement itself makes no choice based on z. -/
def Joint (f : (z : J) → CMatrix (Data k) → X z → ℂ) (p : J → Sample k → ℝ) :=
  ∃ (L : Layers) (a : L.Rows (Data k))
      (M : (z : J) → Matrix (L.Space (Data k)) (X z) ℂ),
    ∀ z, f z = sample a (M z) ∧ p z = L.measuredMass (embed a * M z)

variable {f : (z : J) → CMatrix (Data k) → X z → ℂ} {p : J → Sample k → ℝ}

theorem Joint.observation (h : Joint f p) (z : J) : Observation (f z) (p z) := by
  obtain ⟨L,a,M,hm⟩ := h
  exact ⟨L,a,M z,hm z⟩

theorem joint_observe [Fintype J] (hf : ∀ z x, Algebraic (fun U => f z U x)) :
    ∃ p, Joint f p := by
  classical
  obtain ⟨L,a,M,h⟩ := realize (fun U (i : Σ z, X z) => f i.1 U i.2)
    (fun i => hf i.1 i.2)
  let N : (z : J) → Matrix (L.Space (Data k)) (X z) ℂ :=
    fun z i x => M i ⟨z,x⟩
  refine ⟨fun z => L.measuredMass (embed a * N z),L,a,N,fun z => ⟨?_,rfl⟩⟩
  exact funext fun U => funext fun x => congrFun (h U) ⟨z,x⟩

end QuantumSwitch.Accuracy.Optimal.Program
