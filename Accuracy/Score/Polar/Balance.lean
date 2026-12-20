import Accuracy.Score.Polar.Kernel

/-!
# Two orders of integration for the Hermitian volume comparison

A single fixed set near the identity suffices. The argument does not
assume that the Gram pushforward already has a density.
-/

open Matrix QIT MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I]
    (ν : Measure (CMatrix I)) [IsAddHaarMeasure ν] (η : Measure (Herm I)) [IsAddHaarMeasure η]
    {s : Set (Herm I)} {g : Herm I → ℝ≥0∞}

def probe (s : Set (Herm I)) : Herm I → ℝ≥0∞ := s.indicator D

theorem probe_measurable (hs : MeasurableSet s) : Measurable (probe s) :=
  (measurable_D I).indicator hs

theorem probe_inner (hc : s ⊆ cone I) (hg : Measurable g) (C : Herm I) :
    (∫⁻ K, probe s C * g (congruence K C) ∂ν) =
      s.indicator (fun _ => ∫⁻ K, g (gram K) ∂ν) C := by
  by_cases h : C ∈ s
  · obtain ⟨A,hA,rfl⟩ := mem_cone_iff.mp (hc h)
    simp only [probe, Set.indicator_of_mem h, D_gram, congruence_gram]
    have h' : Measurable (fun K : CMatrix I => g (gram K)) := hg.comp (gram_continuous I).measurable
    have hl := left_scale ν hA h'
    rw [lintegral_const_mul' _ _ (J_ne_top _), hl,
      ENNReal.mul_inv_cancel_left (J_ne_zero hA) (J_ne_top A)]
  simp [probe, h]

theorem kernel_outer {f : Herm I → ℝ≥0∞} (hf : Measurable f)
    (hs : ∀ C, g C ≠ 0 → C ∈ cone I) (C : Herm I) :
    (∫⁻ K, kernel f C K * g C ∂ν) = (∫⁻ K, kernel f 1 K ∂ν) * g C := by
  rw [lintegral_mul_const _ (kernel_fixed hf C)]
  by_cases h : g C = 0
  · rw [h, mul_zero, mul_zero]
  rw [kernel_constant ν hf (hs C h)]

theorem balance (hs : MeasurableSet s) (hc : s ⊆ cone I)
    (hg : Measurable g) (hp : ∀ C, g C ≠ 0 → C ∈ cone I) :
    η s * (∫⁻ K, g (gram K) ∂ν) = (∫⁻ K, kernel (probe s) 1 K ∂ν) * ∫⁻ C, g C ∂η := by
  have hf := probe_measurable hs
  calc
    _ = ∫⁻ C, ∫⁻ K, probe s C * g (congruence K C) ∂ν ∂η := by
      simp_rw [probe_inner ν hc hg]
      rw [lintegral_indicator hs, setLIntegral_const, mul_comm]
    _ = ∫⁻ K, ∫⁻ C, probe s C * g (congruence K C) ∂η ∂ν := by
      apply lintegral_lintegral_swap
      exact ((hf.comp measurable_fst).mul (hg.comp ((continuous_congruence I).measurable.comp
        (measurable_snd.prodMk measurable_fst)))).aemeasurable
    _ = ∫⁻ K, ∫⁻ C, kernel (probe s) C K * g C ∂η ∂ν := by
      simp_rw [kernel_congruence η hf hg hp]
    _ = ∫⁻ C, ∫⁻ K, kernel (probe s) C K * g C ∂ν ∂η := by
      apply lintegral_lintegral_swap
      exact (((kernel_measurable hf).comp (measurable_snd.prodMk measurable_fst)).mul
        (hg.comp measurable_snd)).aemeasurable
    _ = _ := by simp_rw [kernel_outer ν hf hp, lintegral_const_mul _ hg]

end QuantumSwitch.Accuracy.Score.Polar
