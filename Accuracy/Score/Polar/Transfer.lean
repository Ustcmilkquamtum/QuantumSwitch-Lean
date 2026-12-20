import Accuracy.Score.Polar.Score

/-!
# Transfer of a density from H to the physical success matrix

The same normalization is used for all observables. Both the density
and its gradient are transferred by the flat-volume identity.
-/

open Matrix QIT MeasureTheory MeasureTheory.Measure Set Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal ContDiff
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (ν : Measure (CMatrix I)) [IsAddHaarMeasure ν] (η : Measure (Herm I)) [IsAddHaarMeasure η]
  {p q : ℝ} {f : Herm I → ℝ}

def InWindow (f : Herm I → ℝ) : Prop := ∀ Y, f Y ≠ 0 → ‖Y‖ ≤ 7/16

omit [Nonempty I] in
theorem density_window (w : Window I) (a : ℝ) : InWindow (density w a) :=
  fun Y hY => w.support Y (density_support w a (subset_closure hY))

omit [Nonempty I] in
theorem gradient_window (w : Window I) (a : ℝ) :
    InWindow (fun Y => ‖grad (density w a) Y‖) := by
  intro Y hy
  apply w.support Y
  apply density_support w a
  by_contra h
  have hz : fderiv ℝ (density w a) Y = 0 := fderiv_of_notMem_tsupport ℝ h
  have hg : grad (density w a) Y = 0 := by ext i j; simp [grad,hz,represent,extension]
  exact hy (by simp [hg])

omit [Nonempty I] in
theorem confined (hw : InWindow f) {K : CMatrix I} (hK : K ∈ tsupport (flatDensity p q f)) :
    ‖H p K‖ ≤ 7/16 := by
  have hs : Function.support (flatDensity p q f) ⊆ {X | ‖H p X‖ ≤ 7/16} := by
    intro X hx
    exact hw _ fun h => hx (by simp [flatDensity,h])
  exact closure_minimal hs (isClosed_le (H_smooth (I := I) p).continuous.norm continuous_const) hK

theorem flat_compact (hp : 0 < p) (hq : p ≤ 1/4) (q : ℝ) (hw : InWindow f) :
    HasCompactSupport (flatDensity p q f) := by
  refine (isCompact_closedBall (0:CMatrix I) 1).of_isClosed_subset (isClosed_tsupport _) ?_
  intro K hK
  obtain ⟨_,_,L,hL⟩ := H_interval hp hq (confined hw hK)
  rw [Metric.mem_closedBall, dist_zero_right, TwoSided.opNorm_le_one_iff_gram_le_one, hL.complete]
  exact sub_le_self _ (posSemidef_conjTranspose_mul_self L).nonneg

def multiplier (p : ℝ) : ℝ := ((ratio ν (η.map (fromH p)))⁻¹).toReal

theorem multiplier_pos (hp : 0 < p) : 0 < multiplier ν η p := by
  let _ := flat_affine η hp
  exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (ratio_finite _ _))
    (ENNReal.inv_ne_top.mpr (ratio_pos _ _))

theorem transfer_nn (hp : 0 < p) (hq : p ≤ 1/4)
    {g : Herm I → ℝ≥0∞} (hg : Measurable g) (hw : ∀ Y, g Y ≠ 0 → ‖Y‖ ≤ 7/16) :
    (∫⁻ K, ENNReal.ofReal (multiplier ν η p) * g (H p K) ∂ν) = ∫⁻ Y, g Y ∂η := by
  let _ := flat_affine η hp
  have hc : Measurable (fun C => g (shift p C)) :=
    hg.comp (shift_smooth (I := I) p).continuous.measurable
  have h := flat_gram ν (η.map (fromH p)) hc fun _ ha => shift_cone hp hq (hw _ ha)
  rw [lintegral_map hc (fromH_smooth (I := I) p).continuous.measurable] at h
  simp_rw [shift_fromH hp] at h
  have hm : Measurable (fun K => g (H p K)) := hg.comp (H_smooth (I := I) p).continuous.measurable
  rw [lintegral_const_mul _ hm, multiplier, ENNReal.ofReal_toReal
    (ENNReal.inv_ne_top.mpr (ratio_pos _ _))]
  unfold H
  rw [h, ENNReal.inv_mul_cancel_left (ratio_pos _ _) (ratio_finite _ _)]

theorem transfer (hp : 0 < p) (hq : p ≤ 1/4) (hf : Continuous f)
    (hw : InWindow f) (hn : ∀ Y, 0 ≤ f Y) (hi : Integrable f η) :
    (∫ K, flatDensity p (multiplier ν η p) f K ∂ν) = ∫ Y, f Y ∂η := by
  have hm := (multiplier_pos ν η hp).le
  have hh : Continuous (flatDensity p (multiplier ν η p) f) :=
    continuous_const.mul (hf.comp (H_smooth (I := I) p).continuous)
  have hj := hh.integrable_of_hasCompactSupport (μ := ν) (flat_compact hp hq _ hw)
  have hz (K : CMatrix I) : 0 ≤ flatDensity p (multiplier ν η p) f K :=
    mul_nonneg hm (hn _)
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hz) (integral_nonneg hn)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall hz),
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
  simp only [flatDensity, ENNReal.ofReal_mul hm]
  apply transfer_nn ν η hp hq hf.measurable.ennreal_ofReal
  exact fun Y hy => hw Y fun h => hy (by simp [h])

def law (ν : Measure (CMatrix I)) (p q : ℝ) (g : Herm I → ℝ) : Measure (CMatrix I) :=
  ν.withDensity (fun K => ENNReal.ofReal (flatDensity p q g K))

theorem law_map (hp : 0 < p) (hq : p ≤ 1/4) (hf : Continuous f) (hw : InWindow f) :
    (law ν p (multiplier ν η p) f).map (H p) =
      η.withDensity (fun Y => ENNReal.ofReal (f Y)) := by
  have hm := (multiplier_pos ν η hp).le
  ext s hs
  have hl := transfer_nn ν η hp hq (g := s.indicator (fun Y => ENNReal.ofReal (f Y)))
    (hf.measurable.ennreal_ofReal.indicator hs) fun Y hy => hw Y fun h => hy (by simp [h])
  have he (K : CMatrix I) :
      ENNReal.ofReal (multiplier ν η p) *
        s.indicator (fun Y => ENNReal.ofReal (f Y)) (H p K) =
      ((H p ⁻¹' s).indicator (fun X => ENNReal.ofReal
        (flatDensity p (multiplier ν η p) f X))) K := by
    by_cases hh : H p K ∈ s <;> simp [hh,flatDensity,ENNReal.ofReal_mul hm]
  have hk := (H_smooth (I := I) p).continuous.measurable
  simp_rw [he, lintegral_indicator (hk hs), lintegral_indicator hs] at hl
  rw [Measure.map_apply hk hs, law,withDensity_apply _ (hk hs),withDensity_apply _ hs]
  exact hl

end QuantumSwitch.Accuracy.Score.Polar
