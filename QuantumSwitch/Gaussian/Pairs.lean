import QuantumSwitch.Gaussian.SquareMean

/-! # Two independent polar decompositions -/

open MeasureTheory Matrix QIT QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

theorem middle_swap {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun z : A × B × C => (z.2.1,z.1,z.2.2))
      (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) :=
  (measurePreserving_prodAssoc ν μ ρ).comp
    (((Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id ρ)).comp
      (measurePreserving_prodAssoc μ ν ρ).symm)

theorem interleave {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) (τ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite τ] :
    MeasurePreserving (fun z : (A × B) × C × D => ((z.1.1,z.2.1),z.1.2,z.2.2))
      ((μ.prod ν).prod (ρ.prod τ)) ((μ.prod ρ).prod (ν.prod τ)) :=
  (measurePreserving_prodAssoc μ ρ (ν.prod τ)).symm.comp
    (((MeasurePreserving.id μ).prod (middle_swap ν ρ τ)).comp
      (measurePreserving_prodAssoc μ ν (ρ.prod τ)))

abbrev DoubleDraw (I : Type) := (I → ℂ) × (I → ℂ)

def doubles (I : Type) [Fintype I] : Measure (DoubleDraw I) := (standard I).prod (standard I)
instance (I : Type) [Fintype I] : IsProbabilityMeasure (doubles I) := by
  unfold doubles
  infer_instance

variable {E K : Type} [Fintype E] [Fintype K] [DecidableEq K] [DecidableEq E] [Nonempty E]
  (ι : K ↪ E)

def twoPolar (z : Pairs E × DoubleDraw (E × K)) : DoubleDraw (E × K) :=
  (polar ι (z.1.1,z.2.1),polar ι (z.1.2,z.2.2))

set_option maxHeartbeats 600000 in
theorem twoPolar_preserving : MeasurePreserving (twoPolar ι)
    ((law E).prod (doubles (E × K))) (doubles (E × K)) :=
  ((polar_preserving ι).prod (polar_preserving ι)).comp
    (interleave (unitaryHaarMeasure (a := E)) (unitaryHaarMeasure (a := E)) (standard (E × K)) (standard (E × K)))

theorem mean_twoPolar {f : DoubleDraw (E × K) → ℝ} (hi : Integrable f (doubles (E × K))) :
    (∫ U : Pairs E, ∫ x, f (twoPolar ι (U,x)) ∂doubles (E × K) ∂law E) =
      ∫ x, f x ∂doubles (E × K) := by
  rw [← pull_integral (twoPolar_preserving ι) hi.aestronglyMeasurable]
  exact (integral_prod _ ((twoPolar_preserving ι).integrable_comp_of_integrable hi)).symm

end QuantumSwitch.Gaussian
