import Accuracy.Score.Wirtinger.Draw

/-! # The compact test set lies strictly inside the erasure interval -/

open Matrix QIT Filter MeasureTheory QuantumSwitch.Gaussian Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (u : Cutoff I) {p : ℝ}

theorem scaled_strict {x : Raw I} (hx : x ∈ tsupport u.g) : ‖scaled x‖ ≤ 7/16 := by
  rw [scaled, norm_smul, Complex.norm_real, Real.norm_of_nonneg (σ_pos I).le, σ,
    inv_mul_le_iff₀ (by have := root_pos I; positivity)]
  linarith [u.norm_le x hx]

theorem erasure_strict (hp : 0 < p) {x : Raw I} (hx : x ∈ tsupport u.g) :
    (17 * p / 16) • (1 : CMatrix I) ≤ erasure p x ∧
      erasure p x ≤ (31 * p / 16) • (1 : CMatrix I) := by
  let M := scaled x + (scaled x)ᴴ
  have hn : ‖(8/7:ℝ) • M‖ ≤ 1 := by
    have h := norm_add_le (scaled x) (scaled x)ᴴ
    rw [l2_opNorm_conjTranspose] at h
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    unfold M
    linarith [scaled_strict u hx]
  have hh : ((8/7:ℝ) • M).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial]
    unfold M
    rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  obtain ⟨h₁,h₂⟩ := interval hh hn
  have hl := smul_le_smul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 7/8)
  have hu := smul_le_smul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 7/8)
  rw [smul_smul, show (7/8:ℝ)*(8/7) = 1 by norm_num, one_smul, smul_neg] at hl
  rw [smul_smul, show (7/8:ℝ)*(8/7) = 1 by norm_num, one_smul] at hu
  rw [erasure_real]
  constructor
  · refine le_trans ?_ (smul_le_smul_of_nonneg_left (add_le_add_right hl _) (half_pos hp).le)
    rw [← sub_eq_add_neg, ← sub_smul, smul_smul]
    exact (congrArg (· • (1:CMatrix I)) (by ring : 17*p/16 = p/2*(3-7/8))).le
  · refine (smul_le_smul_of_nonneg_left (add_le_add_right hu _) (half_pos hp).le).trans ?_
    rw [← add_smul, smul_smul]
    exact (congrArg (· • (1:CMatrix I)) (by ring : p/2*(3+7/8) = 31*p/16)).le

def Interior (p : ℝ) (K : CMatrix I) : Prop :=
  (17 * p / 16) • (1 : CMatrix I) ≤ 1 - gram K ∧
    1 - gram K ≤ (31 * p / 16) • (1 : CMatrix I)

theorem sample_interior (hp : 0 < p) (hq : p ≤ 1/4) {ω : Sample I} (hω : ω ∈ region u) :
    Interior p (sample p ω) := by
  change Interior p (act ω.2 (seed p ω.1))
  rw [Interior, gram_act, seed_gram hp hq (scaled_le u ω.1 hω.1), success, sub_sub_cancel]
  exact erasure_strict u hp hω.1

variable [MeasurableSpace (CMatrix I)]

theorem ideal_probability (ν : Measure (CMatrix I)) [IsProbabilityMeasure ν]
    (hk : ∀ᵐ K ∂ν, IsUnit K) : (∫ K, J ideal K ∂ν) = -(1 - 1 / (Fintype.card I : ℂ)^2) := by
  have he : J ideal =ᵐ[ν] (fun _ => -(1 - 1 / (Fintype.card I : ℂ)^2)) :=
    hk.mono fun _ h => ideal_J h
  rw [integral_congr_ae he, integral_const, probReal_univ, one_smul]

end QuantumSwitch.Accuracy.Score.Wirtinger
