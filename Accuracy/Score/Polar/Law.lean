import Accuracy.Score.Polar.Transfer
import Accuracy.Score.Polar.Normalize
import Accuracy.Score.Polar.ByParts

/-! # Physical integration by parts with the prescribed density -/

open Matrix QIT MeasureTheory MeasureTheory.Measure Set Filter QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal ContDiff
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (ν : Measure (CMatrix I)) [IsAddHaarMeasure ν] (η : Measure (Herm I)) [IsAddHaarMeasure η]
  {p q : ℝ} {f : Herm I → ℝ}

omit [Nonempty I] in
private theorem density_measurable (p q : ℝ) (hf : Continuous f) :
    Measurable (fun K => ENNReal.ofReal (flatDensity p q f K)) :=
  (continuous_const.mul (hf.comp (H_smooth (I := I) p).continuous)).measurable.ennreal_ofReal

theorem law_probability (hp : 0 < p) (hq : p ≤ 1/4) (hf : Continuous f) (hw : InWindow f)
    (hn : ∀ Y, 0 ≤ f Y) (hi : Integrable f η) (hu : (∫ Y, f Y ∂η) = 1) :
    IsProbabilityMeasure (law ν p (multiplier ν η p) f) := by
  let q := multiplier ν η p
  have hm := (multiplier_pos ν η hp).le
  have hc : Continuous (flatDensity p q f) :=
    continuous_const.mul (hf.comp (H_smooth (I := I) p).continuous)
  have hj := hc.integrable_of_hasCompactSupport (μ := ν) (flat_compact hp hq _ hw)
  have hz (K : CMatrix I) : 0 ≤ flatDensity p q f K := mul_nonneg hm (hn _)
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall hz),
    transfer ν η hp hq hf hw hn hi,hu,ENNReal.ofReal_one]

omit [Nonempty I] [IsAddHaarMeasure ν] in
theorem law_support (p q : ℝ) (hf : Continuous f) :
    ∀ᵐ K ∂law ν p q f, K ∈ tsupport (flatDensity p q f) := by
  rw [law,ae_withDensity_iff (density_measurable p q hf)]
  filter_upwards with K hk
  apply subset_closure
  exact fun h => hk (by simp [h])

theorem physical_parts (hp : 0 < p) (hq : p ≤ 1/4) (hc : 0 < q)
    (hf : ContDiff ℝ ∞ f) (hw : InWindow f) (hn : ∀ Y, 0 ≤ f Y)
    {r : CMatrix I → CMatrix I} (hr : ContDiff ℝ 1 r) :
    MeanIdentity (law ν p q f) (Wirtinger.J r) (fun K => (score p f K * r K).trace) := by
  let φ := flatDensity p q f
  have hφ : ContDiff ℝ 1 φ := (flatDensity_smooth p q hf).of_le (by simp)
  have hs := flat_compact hp hq q hw
  have hu (K : CMatrix I) (hk : K ∈ tsupport φ) : IsUnit K :=
    (H_interval hp hq (confined hw hk)).1
  have hz (K : CMatrix I) : 0 ≤ φ K := mul_nonneg hc.le (hn _)
  have hd (K : CMatrix I) : dual φ K = (φ K:ℂ) • score p f K := by
    by_cases hK : IsUnit K
    · exact (dual_formula (hf.of_le (by simp)) p q hK).trans (score_weighted hn p q K).symm
    have h₀ : φ K = 0 := image_eq_zero_of_notMem_tsupport (mt (hu K) hK)
    rw [dual_zero hφ hz h₀, h₀,Complex.ofReal_zero,zero_smul]
  have h := flat_parts ν hφ hs hu hr
  have hm : Measurable (fun K => ENNReal.ofReal (φ K)) := hφ.continuous.measurable.ennreal_ofReal
  have hlt : ∀ᵐ K ∂ν, ENNReal.ofReal (φ K) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hreal (K : CMatrix I) : (ENNReal.ofReal (φ K)).toReal = φ K := ENNReal.toReal_ofReal (hz K)
  simp only [hd,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at h
  constructor
  · rw [law,integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable hlt]
    simpa only [hreal,Complex.real_smul] using h.left
  · rw [law,integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable hlt]
    simpa only [hreal,Complex.real_smul] using h.right
  · rw [law,integral_withDensity_eq_integral_toReal_smul hm hlt,
      integral_withDensity_eq_integral_toReal_smul hm hlt]
    simpa only [hreal,Complex.real_smul] using h.eq

theorem score_estimate (hp : 0 < p) (hq : p ≤ 1/4) (w : Window I) {a : ℝ} (ha : 0 < a)
    (hg : (∫ Y, ‖grad (density w a) Y‖ ∂η) ≤ 912 * (Fintype.card I : ℝ)) :
    let g := density w a
    let μ := law ν p (multiplier ν η p) g
    Integrable (score p g) μ ∧ (∫ K, ‖score p g K‖ ∂μ) ≤ 1824 / p := by
  let g := density w a
  let q := multiplier ν η p
  let φ := flatDensity p q g
  let a₀ := 2 / ((Fintype.card I : ℝ) * p)
  let B := fun Y => ‖grad g Y‖
  let major := flatDensity p q B
  have hφ : Continuous φ := (flatDensity_smooth p q (density_smooth w a)).continuous
  have hc : 0 < q := multiplier_pos ν η hp
  have h₀ : 0 ≤ a₀ := by unfold a₀; positivity
  have hn : ∀ Y, 0 ≤ g Y := density_nonneg w ha.le
  have hz (K : CMatrix I) : 0 ≤ φ K := mul_nonneg hc.le (hn _)
  have hs : ContDiff ℝ 1 g := (density_smooth w a).of_le (by simp)
  have hb : Continuous B := (grad_continuous hs).norm
  have hi : Integrable B η := (density_gradient_integrable η w a).norm
  have hm : Integrable major ν :=
    (show Continuous major from continuous_const.mul (hb.comp (H_smooth (I := I) p).continuous)).integrable_of_hasCompactSupport
      (flat_compact hp hq _ (gradient_window w a))
  have ht : (∫ K, major K ∂ν) = ∫ Y, B Y ∂η :=
    transfer ν η hp hq hb (gradient_window w a) (fun _ => norm_nonneg _) hi
  have hub (K : CMatrix I) : ‖φ K • score p g K‖ ≤ a₀ * major K := by
    rw [norm_smul,Real.norm_of_nonneg (hz K)]
    exact score_bound hp hc hn K
  have hw : Integrable (fun K => φ K • score p g K) ν :=
    (hm.const_mul a₀).mono' (hφ.measurable.smul (measurable_score hs)).aestronglyMeasurable
      (Eventually.of_forall hub)
  have hmf : Measurable (fun K => ENNReal.ofReal (φ K)) := hφ.measurable.ennreal_ofReal
  have hlt : ∀ᵐ K ∂ν, ENNReal.ofReal (φ K) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he (K : CMatrix I) : (ENNReal.ofReal (φ K)).toReal = φ K := ENNReal.toReal_ofReal (hz K)
  change Integrable (score p g) (law ν p q g) ∧ _ ≤ _
  constructor
  · rw [law,integrable_withDensity_iff_integrable_smul₀' hmf.aemeasurable hlt]
    simpa only [he] using hw
  · change (∫ K, ‖score p g K‖ ∂law ν p q g) ≤ _
    rw [law,integral_withDensity_eq_integral_toReal_smul hmf hlt]
    have hi' := integral_mono hw.norm (hm.const_mul a₀) hub
    rw [integral_const_mul,ht] at hi'
    have he' (K : CMatrix I) : ‖φ K • score p g K‖ = φ K * ‖score p g K‖ := by
      rw [norm_smul,Real.norm_of_nonneg (hz K)]
    simp only [he'] at hi'
    simp only [he,smul_eq_mul]
    refine hi'.trans ((mul_le_mul_of_nonneg_left hg h₀).trans_eq ?_)
    unfold a₀
    field_simp
    ring

end QuantumSwitch.Accuracy.Score.Polar
