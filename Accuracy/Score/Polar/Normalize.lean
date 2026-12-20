import Accuracy.Score.Polar.Density
import Accuracy.Score.Polar.Net

/-!
# Normalization and integrated gradient of the Hermitian cutoff density

The normalizing mass of the window is at least one half. The gradient
therefore costs at most 16 from differentiating the window and at most
896 k from differentiating the quadratic exponential.
-/

open Matrix QIT MeasureTheory MeasureTheory.Measure Set Filter
open scoped Matrix.Norms.L2Operator ENNReal ContDiff
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (η : Measure (Herm I)) [IsAddHaarMeasure η]

theorem normal_mass (w : Window I) : 1/2 ≤ ∫ H, w.ξ H ∂normal I := by
  let s := {H : Herm I | 1/4 < ‖H‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const measurable_id.norm
  have hm : 1/2 ≤ (normal I).real sᶜ := by
    rw [measureReal_compl hs, probReal_univ]
    have ht : (normal I).real s ≤ 1/2 := (note_tail I).1.trans (note_tail I).2
    linarith
  rw [← integral_indicator_one hs.compl] at hm
  refine hm.trans (integral_mono ((integrable_const 1).indicator hs.compl)
    (w.smooth.continuous.integrable_of_hasCompactSupport w.compact) ?_)
  intro H
  by_cases hh : H ∈ sᶜ
  · rw [Set.indicator_of_mem hh, w.plateau _ (not_lt.mp hh)]; exact le_rfl
  rw [Set.indicator_of_notMem hh]
  exact (w.bounds H).1

omit [IsAddHaarMeasure η] in
theorem normal_integral {a : ℝ} (ha : 0 < a)
    (hn : normal I = η.withDensity (fun H => ENNReal.ofReal (a * bell H)))
    (f : Herm I → ℝ) :
    (∫ H, f H ∂normal I) = ∫ H, a * bell H * f H ∂η := by
  have hm : Measurable (fun H : Herm I => ENNReal.ofReal (a * bell H)) :=
    (continuous_const.mul (bell_smooth I).continuous).measurable.ennreal_ofReal
  rw [hn, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg ha.le (bell_pos _).le)]

omit [Nonempty I] in
theorem density_gradient_integrable (w : Window I) (a : ℝ) :
    Integrable (grad (density w a)) η := by
  apply (grad_continuous ((density_smooth w a).of_le (by simp))).integrable_of_hasCompactSupport
  exact ((density_compact w a).fderiv ℝ).comp_left (g := represent) (by
    ext i j
    simp [represent, extension])

theorem normalized (w : Window I) :
    ∃ a : ℝ, 0 < a ∧ (∫ H, density w a H ∂η) = 1 ∧
      (∫ H, ‖grad (density w a) H‖ ∂η) ≤ 912 * (Fintype.card I : ℝ) := by
  obtain ⟨b,hb,hn⟩ := normal_density η
  let z := ∫ H, w.ξ H ∂normal I
  have hz : 1/2 ≤ z := normal_mass w
  have hp : 0 < z := by linarith
  let a := b / z
  have ha : 0 < a := div_pos hb hp
  have hb' : (∫ H : Herm I, b * bell H ∂η) = 1 := by
    simpa using (normal_integral η hb hn (fun _ => 1)).symm
  have hbI : Integrable (fun H : Herm I => b * bell H) η := by
    by_contra h
    rw [integral_undef h] at hb'
    exact zero_ne_one hb'
  have ht : (∫ H, density w a H ∂η) = 1 := by
    have he (H : Herm I) : density w a H = b * bell H * w.ξ H / z := by
      unfold density a
      ring
    simp_rw [he]
    rw [integral_div, ← normal_integral η hb hn, div_self hp.ne']
  refine ⟨a,ha,ht,?_⟩
  have hi := (density_smooth w a).continuous.integrable_of_hasCompactSupport
    (μ := η) (density_compact w a)
  have hm : ∀ H : Herm I, ‖grad (density w a) H‖ ≤
      16 * (b * bell H) + (7/8 * rate I) * density w a H := by
    intro H
    refine (density_grad_bound w ha.le H).trans (add_le_add_left ?_ _)
    have hl : a ≤ 2*b := (div_le_iff₀ hp).mpr (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right hl (bell_pos H).le]
  have hu := integral_mono (density_gradient_integrable η w a).norm
    ((hbI.const_mul 16).add (hi.const_mul (7/8 * rate I))) hm
  simp only [Pi.add_apply] at hu
  rw [integral_add (hbI.const_mul 16) (hi.const_mul _), integral_const_mul, hb',
    integral_const_mul, ht, rate] at hu
  have hk : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  linarith

end QuantumSwitch.Accuracy.Score.Polar
