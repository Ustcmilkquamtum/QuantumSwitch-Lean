import QuantumSwitch.Gaussian.Transfer

/-! # Controlling a bounded observable away from an exceptional event -/

open MeasureTheory
noncomputable section
namespace QuantumSwitch.Gaussian

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → ℝ} {s : Set X} {b B : ℝ}

theorem exceptional (hf : Integrable f μ) (hs : MeasurableSet s) (hb : 0 ≤ b)
    (h : ∀ x, x ∉ s → f x ≤ b) (hu : ∀ x, f x ≤ B) :
    (∫ x, f x ∂μ) ≤ b + μ.real s * B := by
  have hc : Integrable (s.indicator (fun _ => B)) μ := (integrable_const B).indicator hs
  have he : (∫ x, f x ∂μ) ≤ (∫ x, b + s.indicator (fun _ => B) x ∂μ) := by
    refine integral_mono hf ((integrable_const b).add hc) fun x => ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      exact (hu x).trans (le_add_of_nonneg_left hb)
    rw [Set.indicator_of_notMem hx,add_zero]
    exact h x hx
  simpa [integral_add (integrable_const b) hc,integral_indicator_const _ hs] using he

end QuantumSwitch.Gaussian
