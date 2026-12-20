import Accuracy.Score.Wirtinger.Field
import Accuracy.Score.Ensemble

/-! # Mean operator norm of the score after normalization -/

open Matrix QIT QuantumSwitch.Gaussian MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (u : Cutoff I) {p : ℝ}

def Z := ∫ x, u.F (array x) ∂standard (I × I)

theorem Z_ge : 1/2 ≤ Z u := u.mass

theorem Z_pos : 0 < Z u := lt_of_lt_of_le (by norm_num) (Z_ge u)

theorem Z_integral : (∫ x, u.g x ∂standard (I × I)) = (Z u : ℂ) := by
  rw [Z, ← integral_complex_ofReal]
  rfl

theorem g_integrable : Integrable u.g (standard (I × I)) := u.integrable.ofReal

theorem weighted_continuous (p : ℝ) : Continuous (weighted u p) := by
  have hg : Continuous (fun x => flat (u.densityScore x)) := by
    apply continuous_pi
    intro i
    simp only [flat, Cutoff.densityScore, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, Matrix.conjTranspose_apply, array, Matrix.of_apply,
      Cutoff.grad]
    exact (u.smooth_g.continuous.mul (continuous_apply i).star).sub
      (continuous_wir i u.smooth_g)
  have hd : Continuous u.densityScore := (reshape I).continuous.comp hg
  exact (continuous_const (y := factor I p)).smul ((centering I).toContinuousLinearMap.continuous.comp hd)

theorem weighted_integrable (hp : 0 < p) :
    Integrable (weighted u p) (standard (I × I)) := by
  exact (integrable_const (2048 / p)).mono' (weighted_continuous u p).aestronglyMeasurable
    (Filter.Eventually.of_forall (weighted_bound u hp))

theorem weighted_norm (p : ℝ) (x : Raw I) :
    ‖weighted u p x‖ = u.F (array x) * ‖S u p x‖ := by
  rw [← S_weighted, norm_smul, Cutoff.g, Complex.norm_real, Real.norm_of_nonneg (u.bounds _).1]

theorem S_integrable (hp : 0 < p) :
    Integrable (fun x => u.F (array x) * ‖S u p x‖) (standard (I × I)) := by
  simp only [← weighted_norm]; exact (weighted_integrable u hp).norm

theorem S_mean (hp : 0 < p) :
    (∫ x, u.F (array x) * ‖S u p x‖ ∂standard (I × I)) / Z u ≤ 4096 / p := by
  rw [div_le_iff₀ (Z_pos u)]
  refine (integral_mono (S_integrable u hp) (integrable_const (2048 / p))
    (S_bound u hp)).trans ?_
  rw [integral_const, probReal_univ, one_smul]
  have := mul_le_mul_of_nonneg_left (Z_ge u) (by positivity : (0:ℝ) ≤ 4096 / p)
  exact (show (2048:ℝ) / p = 4096 / p * (1 / 2) by ring).le.trans this

end QuantumSwitch.Accuracy.Score.Wirtinger
