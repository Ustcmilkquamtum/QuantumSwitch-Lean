import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Finite exceptional sets for collections of tests -/

open Finset MeasureTheory
noncomputable section
namespace QuantumSwitch.Gaussian

variable {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

theorem pull {f : X → Y} (hf : MeasurePreserving f μ ν)
    {s : Set Y} (hs : MeasurableSet s) :
    μ.real {x | f x ∈ s} = ν.real s := by
  unfold Measure.real
  rw [← hf.map_eq,Measure.map_apply hf.measurable hs]
  rfl

theorem union_bound [IsFiniteMeasure μ] {s : Finset I} {S : Set X} (f : I → Set X)
    (h : ∀ x, (∀ i ∈ s, x ∉ f i) → x ∉ S)
    {b : ℝ} (hb : ∀ i ∈ s, μ.real (f i) ≤ b) :
    μ.real S ≤ (s.card:ℝ)*b := by
  have he : S ⊆ ⋃ i ∈ s, f i := by
    intro x hx
    by_contra ha
    exact h x (fun i hi hi' => ha (Set.mem_iUnion₂.mpr ⟨i,hi,hi'⟩)) hx
  refine (measureReal_mono he (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  exact (sum_le_sum hb).trans_eq (by simp)

end QuantumSwitch.Gaussian
