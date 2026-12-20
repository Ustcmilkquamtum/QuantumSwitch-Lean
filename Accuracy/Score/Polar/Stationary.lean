import Accuracy.Score.Polar.Theorem

/-! # Invariance of the physical law under Haar rotation -/

open Matrix QIT MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (ν : Measure (CMatrix I)) [IsAddHaarMeasure ν]
    {g : Herm I → ℝ} {p q : ℝ}

omit [Nonempty I] in
theorem law_rotate (hg : Continuous g) (U : Rotation I) :
    MeasurePreserving (Wirtinger.act U) (law ν p q g) (law ν p q g) := by
  have hm := (Wirtinger.act U).continuous.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  let t := Wirtinger.act U ⁻¹' s
  let φ (K : CMatrix I) := ENNReal.ofReal (flatDensity p q g K)
  have hφ : Measurable φ :=
    (continuous_const.mul (hg.comp (H_smooth (I := I) p).continuous)).measurable.ennreal_ofReal
  have hv : U.valᵀ ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul,
      show U.valᴴ * U.val = 1 from U.property.1, Matrix.transpose_one]
  let V : Rotation I := ⟨U.valᵀ,hv⟩
  have he (K : CMatrix I) : t.indicator φ K = s.indicator φ (V.val * K) := by
    have hi : φ (V.val * K) = φ K := by
      unfold φ flatDensity H
      rw [rotation_gram]
    by_cases hk : V.val * K ∈ s
    · rw [Set.indicator_of_mem (show K ∈ t from hk),Set.indicator_of_mem hk,hi]
    rw [Set.indicator_of_notMem (show K ∉ t from hk),Set.indicator_of_notMem hk]
  rw [Measure.map_apply hm hs,law,withDensity_apply _ (hm hs),withDensity_apply _ hs]
  change (∫⁻ K in t, φ K ∂ν) = ∫⁻ K in s, φ K ∂ν
  rw [← lintegral_indicator (hm hs),← lintegral_indicator hs]
  exact (lintegral_congr he).trans (rotation_invariant ν (hφ.indicator hs) V)

def spin (z : CMatrix I × Rotation I) := Wirtinger.act z.2 z.1

theorem law_spin (hg : Continuous g) [IsProbabilityMeasure (law ν p q g)] :
    MeasurePreserving spin ((law ν p q g).prod unitaryHaarMeasure) (law ν p q g) := by
  have hm : Measurable (spin (I := I)) :=
    (((Wirtinger.act_continuous I).comp continuous_snd).clm_apply continuous_fst).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.prod_apply_symm (hm hs)]
  have he (U : Rotation I) :
      law ν p q g ((fun x => (x,U)) ⁻¹' spin ⁻¹' s) = law ν p q g s :=
    (law_rotate ν hg U).measure_preimage hs.nullMeasurableSet
  simp only [he,lintegral_const,measure_univ,mul_one]

theorem orbit_identity (hg : Continuous g) [IsProbabilityMeasure (law ν p q g)]
    {r : CMatrix I → ℂ} (hr : Integrable r (law ν p q g)) :
    let m := fun K => ∫ U : Rotation I, r (Wirtinger.act U K) ∂unitaryHaarMeasure
    Integrable m (law ν p q g) ∧ (∫ K, r K ∂law ν p q g) = ∫ K, m K ∂law ν p q g := by
  have h := law_spin (p := p) (q := q) ν hg
  have hi := h.integrable_comp_of_integrable hr
  refine ⟨hi.integral_prod_left,?_⟩
  refine Eq.trans ?_ (integral_prod _ hi)
  have hm : AEStronglyMeasurable r (((law ν p q g).prod unitaryHaarMeasure).map spin) := by
    rw [h.map_eq]
    exact hr.aestronglyMeasurable
  exact (congrArg (fun μ => ∫ x, r x ∂μ) h.map_eq.symm).trans
    (integral_map h.measurable.aemeasurable hm)

end QuantumSwitch.Accuracy.Score.Polar
