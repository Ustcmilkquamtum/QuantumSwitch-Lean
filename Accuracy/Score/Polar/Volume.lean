import Accuracy.Score.Polar.Balance

/-!
# Flat complex volume maps to flat Hermitian volume on the positive cone

Both choices of additive Haar measure are arbitrary. The normalization
constant is the ratio of the volumes of a single neighborhood of the
identity and its preimage under the Gram map.
-/

open Matrix QIT MeasureTheory MeasureTheory.Measure Set Metric
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (ν : Measure (CMatrix I)) [IsAddHaarMeasure ν] (η : Measure (Herm I)) [IsAddHaarMeasure η]

def patch (I : Type) [Fintype I] [DecidableEq I] : Set (Herm I) :=
  cone I ∩ ball 1 1

theorem patch_open (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    IsOpen (patch I) := (cone_open I).inter isOpen_ball

omit [Nonempty I] in
theorem patch_one : (1 : Herm I) ∈ patch I := ⟨one_mem, mem_ball_self one_pos⟩

omit [Nonempty I] in
theorem patch_finite : η (patch I) ≠ ⊤ :=
  ((measure_mono (show patch I ⊆ ball 1 1 from inter_subset_right)).trans_lt
    measure_ball_lt_top).ne

theorem patch_pos : η (patch I) ≠ 0 :=
  ((patch_open I).measure_pos η ⟨_,patch_one⟩).ne'

theorem lift_pos : ν (gram ⁻¹' patch I) ≠ 0 :=
  (((patch_open I).preimage (gram_continuous I)).measure_pos ν
    ⟨1, show gram (1 : CMatrix I) ∈ patch I by
      rw [show gram (1 : CMatrix I) = 1 from Subtype.ext (by simp [gram])]
      exact patch_one⟩).ne'

theorem lift_finite : ν (gram ⁻¹' patch I) ≠ ⊤ := by
  have h : gram ⁻¹' patch I ⊆ ball (0 : CMatrix I) 2 := by
    intro K hk
    have hh : dist (gram K) 1 < 1 := hk.2
    rw [dist_eq_norm] at hh
    change ‖Kᴴ * K - 1‖ < 1 at hh
    have hb := norm_le_norm_sub_add (Kᴴ * K) (1 : CMatrix I)
    rw [norm_one, Matrix.l2_opNorm_conjTranspose_mul_self] at hb
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith
  exact ((measure_mono h).trans_lt measure_ball_lt_top).ne

def ratio : ℝ≥0∞ := (η (patch I))⁻¹ * ν (gram ⁻¹' patch I)

theorem ratio_pos : ratio ν η ≠ 0 :=
  mul_ne_zero (ENNReal.inv_ne_zero.mpr (patch_finite η)) (lift_pos ν)

theorem ratio_finite : ratio ν η ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (patch_pos η)) (lift_finite ν)

include η in
theorem probe_mass :
    (∫⁻ K, kernel (probe (patch I)) 1 K ∂ν) = ν (gram ⁻¹' patch I) := by
  let s := patch I
  have hm := (patch_open I).measurableSet
  have hw : ∀ C : Herm I, (s.indicator (1 : Herm I → ℝ≥0∞)) C ≠ 0 → C ∈ cone I := by
    intro C hc
    exact (Set.mem_of_indicator_ne_zero hc).1
  have h := balance ν η hm inter_subset_left (measurable_one.indicator hm) hw
  rw [← lintegral_map (measurable_one.indicator hm) (gram_continuous I).measurable,
    lintegral_indicator_one hm, Measure.map_apply (gram_continuous I).measurable hm,
    lintegral_indicator_one hm, mul_comm _ (η (patch I))] at h
  have hh := congrArg ((η s)⁻¹ * ·) h
  rw [ENNReal.inv_mul_cancel_left (patch_pos η) (patch_finite η),
    ENNReal.inv_mul_cancel_left (patch_pos η) (patch_finite η)] at hh
  exact hh.symm

theorem flat_gram {g : Herm I → ℝ≥0∞} (hg : Measurable g)
    (hp : ∀ C, g C ≠ 0 → C ∈ cone I) :
    (∫⁻ K, g (gram K) ∂ν) = ratio ν η * ∫⁻ C, g C ∂η := by
  have h := balance ν η (patch_open I).measurableSet inter_subset_left hg hp
  rw [probe_mass ν η] at h
  rw [ratio, mul_assoc, ← h, ENNReal.inv_mul_cancel_left (patch_pos η) (patch_finite η)]

theorem flat_pushforward :
    (ν.map gram).restrict (cone I) = ratio ν η • η.restrict (cone I) := by
  ext s hs
  have h := hs.inter (cone_open I).measurableSet
  have he := flat_gram ν η (g := (s ∩ cone I).indicator 1) (measurable_one.indicator h)
    fun _ hx => (Set.mem_of_indicator_ne_zero hx).2
  rw [← lintegral_map (measurable_one.indicator h) (gram_continuous I).measurable,
      lintegral_indicator_one h, lintegral_indicator_one h] at he
  rw [Measure.restrict_apply hs, Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  exact he

end QuantumSwitch.Accuracy.Score.Polar
