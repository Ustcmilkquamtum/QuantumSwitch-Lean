import QuantumSwitch.Gaussian.CapTail
import QuantumSwitch.Gaussian.MeanBlock
import QuantumSwitch.Haar.Controls

/-! # Uniform expectations for both terms in the mixed derivative estimate -/

open QIT Matrix MeasureTheory QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K R : Type} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
  [Nonempty K] [Nonempty R] (ι : K ↪ K × R)

private theorem independent_estimate {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → Y → ℝ) {s : Set X} {b B : ℝ} (hi : Integrable (Function.uncurry f) (μ.prod ν))
    (h₀ : ∀ x, Integrable (f x) ν) (hs : MeasurableSet s) (hb : 0 ≤ b)
    (h : ∀ x, x ∉ s → (∫ y, f x y ∂ν) ≤ b) (hu : ∀ x y, f x y ≤ B) :
    (∫ z, f z.1 z.2 ∂μ.prod ν) ≤ b + μ.real s * B := by
  have he (x : X) : (∫ y, f x y ∂ν) ≤ B := by
    simpa using integral_mono (h₀ x) (integrable_const B) (hu x)
  exact (integral_prod _ hi).le.trans (exceptional hi.integral_prod_left hs hb h he)

set_option maxHeartbeats 600000 in
theorem mean_cap_estimate (hr : 1000 ≤ Fintype.card R) (hk : Fintype.card R ≤ Fintype.card K) :
    meanCap ι ≤ capLevel K R + 6 * Real.exp (-(Fintype.card K:ℝ)) * Fintype.card K := by
  have ht := independent_estimate (μ := unitaryHaarMeasure) (ν := unitaryHaarMeasure)
    (fun W V => cap (cols ι W) (cols ι V))
    (b := capLevel K R + 3 * Real.exp (-(Fintype.card K:ℝ)) * Fintype.card K)
    (B := Fintype.card K) (columns_integrable ι cap cap_continuous)
    (fun W => (cap_right ι (cols ι W)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (row_bad_measurable ι) (by unfold capLevel; positivity)
    (fun W hw => cap_given ι hr hk (cols_iso ι W) (not_not.mp hw))
    (fun W V => product_cap_iso (cols_iso ι W) (cols_iso ι V))
  refine ht.trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (row_tail ι hr hk)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card K)))).trans_eq ?_
  ring

theorem mean_cap_bound (hr : 1000 ≤ Fintype.card R) (hk : Fintype.card R ≤ Fintype.card K) :
    (Fintype.card R:ℝ)^2 / Fintype.card K * meanCap ι ≤ 2560024 := by
  have hp : 0 < (Fintype.card K:ℝ) := by positivity
  have hq : 0 < (Fintype.card R:ℝ) := by positivity
  have hle : (Fintype.card R:ℝ) ≤ Fintype.card K := by exact_mod_cast hk
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (mean_cap_estimate ι hr hk) (by positivity)
    _ = 1600^2 + 6 * ((Fintype.card R:ℝ)^2 * Real.exp (-(Fintype.card K:ℝ))) := by
      unfold capLevel
      field_simp
    _ ≤ 1600^2 + 6 * ((Fintype.card K:ℝ)^2 * Real.exp (-(Fintype.card K:ℝ))) := by gcongr
    _ ≤ _ := by linarith [small_tail_sq hp.le]

theorem orbit_bounds (hr : 1000 ≤ Fintype.card R) (hk : Fintype.card R ≤ Fintype.card K) :
    OrbitBounds ι 2560024 :=
  ⟨by norm_num, (mean_block_bound ι hr hk).trans (by norm_num), mean_cap_bound ι hr hk⟩

end QuantumSwitch.Gaussian
