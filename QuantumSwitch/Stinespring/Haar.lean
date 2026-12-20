import QuantumSwitch.Stinespring.Environment
import QIT.Symmetry.UnitaryTwirl
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The common hidden Haar dilation law

First choose one Stinespring isometry in the desired environment, then apply
a Haar random unitary to the environment. The law does not depend on the first
choice. All dilations of the specified channel are in its support. The experiment
uses one draw for both calls, even with an intervening channel.
-/

namespace QuantumSwitch.DilationLaw

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {T E R P S : Type}
  [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E] [Nonempty E]
  [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
  [Fintype S] [DecidableEq S] {A : Channel T T}

/-- The chosen unitary Haar probability measure is Haar in the sense of Mathlib. -/
private theorem haar_isHaar : Measure.IsHaarMeasure (unitaryHaarMeasure (a := E)) := by
  unfold unitaryHaarMeasure
  infer_instance

/-- Right translation by a fixed basis change preserves normalized Haar measure. -/
theorem haar_right (U : Matrix.unitaryGroup E ℂ) :
    Measure.map (· * U) unitaryHaarMeasure = unitaryHaarMeasure := by
  have := haar_isHaar (E := E)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- A single Haar unitary is applied to the environment of the chosen dilation. -/
def haar (v : Dilation A E) : DilationLaw A E where
  measure := Measure.map v.rotate unitaryHaarMeasure
  probability := inferInstance

/-- Every dilation in this environment belongs to the topological support. -/
theorem haar_support (v : Dilation A E) : (haar v).measure.support = Set.univ := by
  have := haar_isHaar (E := E)
  have h : (Measure.map v.rotate unitaryHaarMeasure).IsOpenPosMeasure :=
    v.rotate_continuous.isOpenPosMeasure_map v.exists_rotate
  change (Measure.map v.rotate unitaryHaarMeasure).support = Set.univ
  exact Measure.support_eq_univ

omit [Nonempty E] in
private theorem measure_ext {μ ν : DilationLaw A E} (h : μ.measure = ν.measure) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

/-- Same channel and same environment imply the same distribution, independently
of the initial Stinespring or Kraus representation used to generate it. -/
theorem haar_independent (v w : Dilation A E) : haar v = haar w := by
  obtain ⟨U,rfl⟩ := v.exists_rotate w
  apply measure_ext
  change Measure.map v.rotate unitaryHaarMeasure =
    Measure.map (v.rotate U).rotate unitaryHaarMeasure
  have h : (v.rotate U).rotate = v.rotate ∘ (· * U) := by
    funext W
    exact v.rotate_rotate U W
  have hU : Measurable (fun W : Matrix.unitaryGroup E ℂ => W * U) :=
    (continuous_id.mul (continuous_const (y := U))).measurable
  rw [h, ← Measure.map_map v.rotate_continuous.measurable hU, haar_right]

/-- The canonical realization uses an environment of dimension d². -/
def canonicalHaar [Nonempty T] (A : Channel T T) : DilationLaw A (T × T) :=
  haar (Dilation.canonical A)

/-- The common-draw average is a single integral over unitaries. -/
theorem haar_average (v : Dilation A E) (M : Channel ((T × E) × R) (T × P))
    (ρ : State ((T × R) × S)) :
    ((haar v).average M ρ).matrix =
      ∫ U, (idealOutput M ρ (v.rotate U)).matrix ∂unitaryHaarMeasure := by
  rw [average_matrix]
  exact integral_map v.rotate_continuous.measurable.aemeasurable
    ((haar v).idealOutput_integrable M ρ).aestronglyMeasurable

end

end QuantumSwitch.DilationLaw
