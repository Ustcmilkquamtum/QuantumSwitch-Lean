import Accuracy.Score.Polar.Quadratic

/-! # Density of the Hermitian projection of the circular Gaussian -/

open Matrix QIT MeasureTheory MeasureTheory.Measure QuantumSwitch.Gaussian Set
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (η : Measure (Herm I)) [IsAddHaarMeasure η]

theorem separate_flat :
    ∃ c : ℝ≥0∞, (volume : Measure (Raw I)).map (separate I) = c • η.prod η := by
  let μ := (volume : Measure (Raw I)).map (separate I)
  have h : IsAddHaarMeasure μ := (separate I).toContinuousLinearEquiv.isAddHaarMeasure_map _
  have hη : IsAddHaarMeasure (η.prod η) := Measure.prod.instIsAddHaarMeasure η η
  exact ⟨addHaarScalarFactor μ (η.prod η), isAddLeftInvariant_eq_smul μ (η.prod η)⟩

def e (H : Herm I) : ℝ≥0∞ := ENNReal.ofReal (bell H)

omit [Nonempty I] in
theorem measurable_e (I : Type) [Fintype I] [DecidableEq I] :
    Measurable (e (I := I)) := (bell_smooth I).continuous.measurable.ennreal_ofReal

theorem marginal_factor :
    ∃ c : ℝ≥0∞, ∀ g : Herm I → ℝ≥0∞, Measurable g →
      (∫⁻ x, g (sample x) ∂standard (I × I)) = c * ∫⁻ H, e H * g H ∂η := by
  obtain ⟨a,ha⟩ := separate_flat η
  let b := ENNReal.ofReal (Real.pi⁻¹ ^ Fintype.card (I × I))
  refine ⟨b * a * (∫⁻ H, e H ∂η), ?_⟩
  intro g hg
  let G (z : Herm I × Herm I) := (e z.1 * g z.1) * e z.2
  have hm : Measurable (separate I) := (separate I).toContinuousLinearEquiv.continuous.measurable
  have hG : Measurable G :=
    (((measurable_e I).mul hg).comp measurable_fst).mul ((measurable_e I).comp measurable_snd)
  have hx (x : Raw I) : ENNReal.ofReal (Gaussian.density x) * g (sample x) = b * G (separate I x) := by
    rw [density_separate, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (bell_pos _).le]
    unfold b G e sample
    ac_rfl
  have hp : (∫⁻ z, G z ∂η.prod η) = (∫⁻ H, e H * g H ∂η) * ∫⁻ H, e H ∂η :=
    lintegral_prod_mul ((measurable_e I).mul hg).aemeasurable (measurable_e I).aemeasurable
  have hgs : Measurable (fun x => g (sample x)) := hg.comp (sample_continuous I).measurable
  have hGs : Measurable (fun x => G (separate I x)) := hG.comp hm
  rw [standard_density, lintegral_withDensity_eq_lintegral_mul _
    Gaussian.density_continuous.measurable.ennreal_ofReal hgs]
  simp only [Pi.mul_apply, hx]
  rw [lintegral_const_mul _ hGs, ← lintegral_map hG hm, ha,
    lintegral_smul_measure, smul_eq_mul, hp]
  ac_rfl

def normal (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : Measure (Herm I) :=
  (standard (I × I)).map sample

instance normal_probability : IsProbabilityMeasure (normal I) :=
  (Measure.isProbabilityMeasure_map_iff (sample_continuous I).measurable.aemeasurable).mpr inferInstance

theorem normal_tail (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (normal I).real {H | 1/4 < ‖H‖} ≤ 1/2 := by
  have hm : MeasurableSet {H : Herm I | 1/4 < ‖H‖} := measurableSet_lt measurable_const measurable_id.norm
  rw [normal, Measure.real, Measure.map_apply (sample_continuous I).measurable hm]
  exact sample_tail I

theorem normal_density :
    ∃ a : ℝ, 0 < a ∧ normal I = η.withDensity (fun H => ENNReal.ofReal (a * bell H)) := by
  obtain ⟨c,h⟩ := marginal_factor η
  have hu := h 1 measurable_one
  simp only [Pi.one_apply,mul_one,lintegral_const,measure_univ] at hu
  have hn : c ≠ 0 := fun hh => by simp [hh] at hu
  have he : (∫⁻ H, e H ∂η) ≠ 0 := fun hh => by simp [hh] at hu
  have hc : c ≠ ⊤ := fun hh => by simp [hh,ENNReal.top_mul he] at hu
  refine ⟨c.toReal, ENNReal.toReal_pos hn hc, ?_⟩
  ext s hs
  have hw := h (s.indicator 1) (measurable_one.indicator hs)
  rw [← lintegral_map (measurable_one.indicator hs) (sample_continuous I).measurable,
    lintegral_indicator_one hs] at hw
  have hs' (H : Herm I) : e H * s.indicator (1 : Herm I → ℝ≥0∞) H = s.indicator e H := by
    by_cases hH : H ∈ s <;> simp [hH]
  simp_rw [hs', lintegral_indicator hs] at hw
  rw [normal, hw, withDensity_apply _ hs]
  simp only [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
  exact (lintegral_const_mul _ (measurable_e I)).symm

end QuantumSwitch.Accuracy.Score.Polar
