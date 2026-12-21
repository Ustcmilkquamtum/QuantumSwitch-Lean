import Accuracy.Optimal.Shared.Auxiliary.Transforms

/-!
# The positive operator-valued measure behind the collective tests

An event is a Borel set of matrix outcomes. Its effect integrates the
density over the inverse image of that event. This also fixes the integral
of a general scalar test by the same pushforward construction.
-/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Moments Lower Lower.Frame

variable {T X : Type} [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X]
  {R : WordAct T X} {F : (T × T → ℂ) → CMatrix X}

def event (F : (T × T → ℂ) → CMatrix X) (s : Set (CMatrix T)) : CMatrix X :=
  meanMat ((standard (T × T)).restrict (collectiveK ⁻¹' s)) F

def test (F : (T × T → ℂ) → CMatrix X) (f : CMatrix T → ℂ) : CMatrix X :=
  meanMat (standard (T × T)) (fun x => f (collectiveK x) • F x)

omit [DecidableEq T] in
theorem symbol_measurable : Measurable (collectiveK : (T × T → ℂ) → CMatrix T) :=
  (array_continuous.matrix_conjTranspose.mul array_continuous).measurable

omit [DecidableEq T] [Fintype X] [DecidableEq X] in
theorem test_event (F : (T × T → ℂ) → CMatrix X) {s : Set (CMatrix T)} (hs : MeasurableSet s) :
    test F (s.indicator 1) = event F s := by
  ext i j
  let S := collectiveK ⁻¹' s
  change (∫ x, (s.indicator (1 : CMatrix T → ℂ) (collectiveK x) • F x) i j
    ∂standard (T × T)) = ∫ x in S, F x i j ∂standard (T × T)
  rw [← integral_indicator (symbol_measurable hs)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : collectiveK x ∈ s <;> simp [Set.indicator,hx]

theorem event_nonneg (h : Law R F) (s : Set (CMatrix T)) : 0 ≤ event F s :=
  meanMat_nonneg (fun i j => (h.total.int i j).restrict) (fun x => (h.pos x).nonneg)

theorem event_total (h : Law R F) : event F Set.univ = 1 := by
  simpa only [event,Set.preimage_univ,Measure.restrict_univ] using h.total.mean

omit [Fintype X] [DecidableEq X] in
theorem event_support (F : (T × T → ℂ) → CMatrix X) (s : Set (CMatrix T)) :
    event F (s ∩ {K | 0 ≤ K}) = event F s := by
  have hs : collectiveK ⁻¹' (s ∩ {K | 0 ≤ K}) = collectiveK ⁻¹' s := by
    ext x
    simp [collectiveK_pos]
  rw [event,event,hs]

theorem event_additive (h : Law R F) {s : ℕ → Set (CMatrix T)}
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j))) :
    HasSum (fun i => event F (s i)) (event F (⋃ i, s i)) := by
  let S (i : ℕ) := collectiveK ⁻¹' s i
  have hm' : ∀ i, MeasurableSet (S i) := fun i => symbol_measurable (hm i)
  have hd' : Pairwise (fun i j => Disjoint (S i) (S j)) := fun i j hij =>
    (hd hij).preimage _
  have hh (a b : X) :
      HasSum (fun i => event F (s i) a b) (event F (⋃ i, s i) a b) := by
    unfold event
    rw [Set.preimage_iUnion]
    exact hasSum_integral_iUnion hm' hd' (h.total.int a b).integrableOn
  unfold HasSum
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_pi_nhds.mpr
  intro b
  simpa only [Matrix.sum_apply] using! hh a b

/-- A normalized, countably additive operator-valued measure supported
on positive matrices, specified by a Gaussian density. -/
structure Readout (F : (T × T → ℂ) → CMatrix X) : Prop where
  integrable : intMat (standard (T × T)) F
  positive : ∀ s, 0 ≤ event F s
  total : event F Set.univ = 1
  support : ∀ s, event F (s ∩ {K | 0 ≤ K}) = event F s
  additive : ∀ s : ℕ → Set (CMatrix T), (∀ i, MeasurableSet (s i)) →
    Pairwise (fun i j => Disjoint (s i) (s j)) →
    HasSum (fun i => event F (s i)) (event F (⋃ i, s i))
  indicator : ∀ s : Set (CMatrix T), MeasurableSet s → test F (s.indicator 1) = event F s

theorem readout (h : Law R F) : Readout F :=
  ⟨h.total.int,event_nonneg h,event_total h,event_support F,fun _ => event_additive h,
    fun _ => test_event F⟩

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
