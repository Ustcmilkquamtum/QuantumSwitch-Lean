import Accuracy.Score.Polar.Haar
import Accuracy.Score.Polar.Law

/-!
# The flat-density construction of the A.S2.1 score

The two additive Haar measures can have any normalization. The scalar a
normalizes the density in Hermitian coordinates, and q accounts for the
change of volume between the physical and Hermitian variables.
-/

open Matrix QIT MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal ContDiff
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (ν : Measure (CMatrix I)) [IsAddHaarMeasure ν] (η : Measure (Herm I)) [IsAddHaarMeasure η]
  {p : ℝ}

omit [Nonempty I] in
/-- Formula for the density in the coordinates of the note. -/
theorem density_formula (w : Window I) (a : ℝ) (Y : Herm I) :
    density w a Y = a * (w.ξ Y * Real.exp
      (-(1024 * (Fintype.card I:ℝ) * (Y.val * Y.val).trace.re))) := rfl

/-- The full smooth-density version of the physical integration identity. -/
theorem score_parts (hp : 0 < p) (hq : p ≤ 1/4) :
    ∃ (w : Window I) (a q : ℝ), 0 < a ∧ 0 < q ∧
      let g := density w a
      let φ := flatDensity p q g
      let μ := law ν p q g
      let T := score p g
      ContDiff ℝ ∞ g ∧ (∀ Y, 0 ≤ g Y) ∧ (∫ Y, g Y ∂η) = 1 ∧
      (∫ Y, ‖grad g Y‖ ∂η) ≤ 912 * (Fintype.card I : ℝ) ∧
      ContDiff ℝ ∞ φ ∧ (∀ K, 0 ≤ φ K) ∧ HasCompactSupport φ ∧
      IsProbabilityMeasure μ ∧ μ.map (H p) = η.withDensity (fun Y => ENNReal.ofReal (g Y)) ∧
      (∀ᵐ K ∂μ, K ∈ tsupport φ) ∧
      (∀ K ∈ tsupport φ, IsUnit K ∧ Wirtinger.Interior p K ∧ ∃ L, Test p K L) ∧
      StronglyMeasurable T ∧ (∀ K, (T K).trace = 0) ∧ Integrable T μ ∧
      (∫ K, ‖T K‖ ∂μ) ≤ 1824 / p ∧
      ∀ r : CMatrix I → CMatrix I, ContDiff ℝ 1 r →
        Gaussian.MeanIdentity μ (Wirtinger.J r) (fun K => (T K * r K).trace) := by
  obtain ⟨w⟩ := window_exists I
  obtain ⟨a,ha,hm,hg⟩ := normalized η w
  let q := multiplier ν η p
  have hc := multiplier_pos ν η hp
  have hf := density_smooth w a
  have hn := density_nonneg w ha.le
  have hi := hf.continuous.integrable_of_hasCompactSupport (μ := η) (density_compact w a)
  have ht := density_window w a
  have hb := score_estimate ν η hp hq w ha hg
  refine ⟨w,a,q,ha,hc,hf,hn,hm,hg,flatDensity_smooth p q hf,fun K => mul_nonneg hc.le (hn _),
    flat_compact hp hq q ht,law_probability ν η hp hq hf.continuous ht hn hi hm,
    law_map ν η hp hq hf.continuous ht,law_support ν p q hf.continuous,
    fun K hK => H_interval hp hq (confined ht hK),?_,score_trace _ _,hb.1,hb.2,?_⟩
  · exact (measurable_score (p := p) (hf.of_le (by simp))).stronglyMeasurable
  exact fun _ hr => physical_parts ν hp hq hc hf ht hn hr

end QuantumSwitch.Accuracy.Score.Polar
