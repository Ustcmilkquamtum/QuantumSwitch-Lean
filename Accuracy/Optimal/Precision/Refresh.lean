import Accuracy.Optimal.Precision.World

/-!
# Replacing a visible frame by an independent Haar draw

Conditioning on all remaining frames leaves invariant both the joint
distribution and the adjoint integration formula.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000
open MeasureTheory

namespace World

def replace {I T : Type} [DecidableEq I] (i : I) (p : (I → T) × T) : I → T :=
  update p.1 i p.2

theorem replace_continuous {I T : Type} [DecidableEq I] [TopologicalSpace T] (i : I) :
    Continuous (replace (T := T) i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j; simp only [replace,update_self]; exact continuous_snd
  · simp only [replace,update_of_ne h]
    exact (continuous_apply j).comp continuous_fst

theorem replace_preserving {I T : Type} [Fintype I] [DecidableEq I] [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (i : I) :
    MeasurePreserving (replace i) ((Measure.pi (fun _ : I => μ)).prod μ)
      (Measure.pi (fun _ => μ)) := by
  have hm : Measurable (replace (T := T) i) := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · subst j; simp only [replace,update_self]; exact measurable_snd
    · simp only [replace,update_of_ne h]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm,Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  let S := Finset.univ.erase i
  have he : replace i ⁻¹' (Set.pi Set.univ s) = Set.pi (↑S : Set I) s ×ˢ s i := by
    ext p
    constructor
    · intro h
      have hp : ∀ j, replace i p j ∈ s j := fun j => h j (Set.mem_univ _)
      refine ⟨fun j hj => ?_, by simpa [replace] using hp i⟩
      simpa [replace,(Finset.mem_erase.mp hj).1] using hp j
    · intro h j _
      by_cases hj : j = i
      · subst j; simpa [replace] using h.2
      · rw [replace,update_of_ne hj]
        exact h.1 j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  rw [Measure.map_apply hm (MeasurableSet.pi Set.countable_univ (fun j _ => hs j)),he,
    Measure.prod_prod,Measure.pi_pi_finset,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

variable [NeZero k]

theorem integrate_at (l : Label K) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : World k K → E} (hf : Integrable f (law k K)) :
    (∫ w, f w ∂law k K) =
      ∫ w, ∫ V, f (update w l V) ∂unitaryHaarMeasure ∂law k K := by
  have hm : MeasurePreserving (replace l)
      ((law k K).prod unitaryHaarMeasure) (law k K) :=
    replace_preserving _ _
  rw [← hm.map_eq] at hf ⊢
  rw [integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]
  rw [hm.map_eq]
  exact integral_prod (f ∘ replace l) ((integrable_map_measure hf.aestronglyMeasurable
    hm.measurable.aemeasurable).mp hf)

end World

end QuantumSwitch.Accuracy.Optimal.Precision
