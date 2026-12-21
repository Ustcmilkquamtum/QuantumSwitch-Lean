import Accuracy.Optimal.Program.Envelope
import Accuracy.Optimal.Moments.ProbeScore

/-! # The collective measurement on a polynomial prefix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k R : ℕ} [NeZero k] {τ η u : ℝ} {X : Type} [Fintype X]
  {D : Bit → CMatrix (Fin k)}
  {f : CMatrix (Data k) → X → ℂ} {p : Sample k → ℝ}

/-- p is an outcome density with respect to the ordinary complex Gaussian law.
The energy multiplicity can be any finite space. -/
def Observation (f : CMatrix (Data k) → X → ℂ) (p : Sample k → ℝ) :=
  ∃ (L : Layers) (a : L.Rows (Data k)) (M : Matrix (L.Space (Data k)) X ℂ),
    f = sample a M ∧ p = L.measuredMass (embed a * M)

def response (f : CMatrix (Data k) → X → ℂ) (T : CMatrix (Data k)) :=
  ∫ V : Basis k, weight (f (V.val*T)) ∂unitaryHaarMeasure

theorem observe (hf : ∀ x, Algebraic (fun U => f U x)) : ∃ p, Observation f p := by
  obtain ⟨L,a,M,h⟩ := realize f hf
  exact ⟨_,L,a,M,funext h,rfl⟩

namespace Observation

theorem pos (h : Observation f p) (x : Sample k) : 0 ≤ p x := by
  obtain ⟨L,a,M,_,rfl⟩ := h
  exact L.measuredMass_nonneg _ x

theorem normalization (h : Observation f p) :
    Integrable p (standard (Data k × Data k)) ∧
    (∫ x, p x ∂standard (Data k × Data k)) =
      ∫ V : Basis k, weight (f V.val) ∂unitaryHaarMeasure := by
  obtain ⟨L,a,M,rfl,rfl⟩ := h
  exact ⟨(L.measuredMass_mean _).1, (L.measuredMass_mean _).2.trans (sample_mass a M)⟩

theorem score (h : Observation f p) (F : Rule k) (R : ℕ) (hta : 0 ≤ τ) (htb : τ ≤ 1/4)
    (η : ℝ) (D : Bit → CMatrix (Fin k)) :
    Integrable (fun x => scoreSum F R τ η (collectiveK x) D * p x)
      (standard (Data k × Data k)) ∧
    (∫ x, scoreSum F R τ η (collectiveK x) D * p x ∂standard (Data k × Data k)) =
      shiftedCost F R τ η D (response f) := by
  obtain ⟨L,a,M,rfl,rfl⟩ := h
  have hh := measured_scoreSum (embed a * M) F R hta htb η D
  simp_rw [tilted_sample_mass] at hh
  exact hh

end Observation

end QuantumSwitch.Accuracy.Optimal.Program
