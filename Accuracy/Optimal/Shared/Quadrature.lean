import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Positive finite quadrature on compact sample spaces

Apply Carathéodory to the joint evaluations. The finite sample points
and their weights can be used for all subsequent linear combinations.
-/

open MeasureTheory
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared

variable {X E : Type} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def sampleWeights (m : ℕ) : Set (Fin m → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

instance (m : ℕ) : CompactSpace (sampleWeights m) := by
  apply isCompact_iff_compactSpace.mp
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := 0) (b := fun _ : Fin m => (1 : ℝ)))
  · have he : sampleWeights m = (⋂ i, {w : Fin m → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
      ext w
      simp [sampleWeights]
    rw [he]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro w hw
    exact ⟨hw.1,fun i => (Finset.single_le_sum (s := Finset.univ) (f := w)
      (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2⟩

def convexSamples (f : X → E) (m : ℕ)
    (w : sampleWeights m × (Fin m → X)) : E :=
  ∑ i, w.1.val i • f (w.2 i)

theorem compact_hull_image {f : X → E} (hf : Continuous f) :
    IsCompact (convexHull ℝ (Set.range f)) := by
  let N := Module.finrank ℝ E + 2
  have he : convexHull ℝ (Set.range f) =
      ⋃ m : Fin N, Set.range (convexSamples f m.val) := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨ι,inst,z,w,hz,ha,hp,hw,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hle := ha.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
      let m : Fin N := ⟨Fintype.card ι,Nat.lt_succ_of_le hle⟩
      let e : Fin m.val ≃ ι := (Fintype.equivFin ι).symm
      have him (i : ι) : z i ∈ Set.range f := hz ⟨i,rfl⟩
      choose y hy using him
      let u : sampleWeights m.val :=
        ⟨w ∘ e,fun i => (hp _).le,(Equiv.sum_comp e w).trans hw⟩
      refine ⟨m,⟨u,y ∘ e⟩,?_⟩
      change (∑ i : Fin m.val, w (e i) • f (y (e i))) = x
      simp_rw [hy]
      exact (Equiv.sum_comp e (fun i => w i • z i)).trans he
    · rintro ⟨m,⟨w,y⟩,rfl⟩
      exact mem_convexHull_of_exists_fintype w.val (f ∘ y) w.property.1 w.property.2
        (fun i => ⟨y i,rfl⟩) rfl
  rw [he]
  refine isCompact_iUnion fun m => isCompact_range ?_
  unfold convexSamples
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (hf.comp ((continuous_apply i).comp continuous_snd))

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem finite_quadrature (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → E} (hf : Continuous f) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (p : ι → X),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • f (p i) = ∫ x, f x ∂μ := by
  have hh := (convex_convexHull ℝ (Set.range f)).integral_mem
    (compact_hull_image hf).isClosed (μ := μ) (f := f)
    (Filter.Eventually.of_forall fun x => subset_convexHull ℝ (Set.range f) ⟨x,rfl⟩)
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  obtain ⟨ι,inst,w,z,hp,hw,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp hh
  choose y hy using hz
  refine ⟨ι,inst,w,y,hp,hw,?_⟩
  simp_rw [hy]
  exact he

theorem finite_quadrature_family (μ : Measure X) [IsProbabilityMeasure μ]
    {J : Type} [Fintype J] {f : J → X → ℂ} (hf : ∀ j, Continuous (f j)) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (p : ι → X),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ j, ∑ i, w i • f j (p i) = ∫ x, f j x ∂μ := by
  let F : X → J → ℂ := fun x j => f j x
  have hc : Continuous F := continuous_pi hf
  obtain ⟨ι,inst,w,y,hp,hw,he⟩ := finite_quadrature μ hc
  refine ⟨ι,inst,w,y,hp,hw,fun j => ?_⟩
  have hh := congrFun he j
  rw [Finset.sum_apply] at hh
  exact hh.trans ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℂ) j).integral_comp_comm
    (hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))).symm

end QuantumSwitch.Accuracy.Optimal.Shared
