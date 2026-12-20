import Accuracy.Score.Wirtinger.Branch
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A smooth local section for the Gram map

The map on the ambient real space of complex matrices takes H to
KᴴK + H + RᴴR, where R = (Kᴴ)⁻¹H/2. Its derivative at zero is the
identity. Every Hermitian value has Hermitian H, in which case the
displayed value is exactly the Gram matrix of K + R.
-/

open Matrix QIT Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] {K : CMatrix I}

def halfLift (K : CMatrix I) : CMatrix I →L[ℝ] CMatrix I :=
  (1/2:ℝ) • (lift K).toContinuousLinearMap.restrictScalars ℝ

def chart (K H : CMatrix I) := gram K + H + gram (halfLift K H)

theorem chart_zero (K : CMatrix I) : chart K 0 = gram K := by
  simp [chart, gram]

omit [DecidableEq I] in
theorem gram_hermitian (K : CMatrix I) : (gram K)ᴴ = gram K := by
  simp [gram]

theorem chart_hermitian {K H : CMatrix I} (h : (chart K H)ᴴ = chart K H) : Hᴴ = H := by
  simpa only [chart, Matrix.conjTranspose_add, gram_hermitian, add_left_inj, add_right_inj] using h

theorem chart_factor (hu : IsUnit K) {H : CMatrix I} (h : (chart K H)ᴴ = chart K H) :
    gram (K + halfLift K H) = chart K H := by
  have hmul : Kᴴ * halfLift K H = (1/2:ℝ) • H := by
    change Kᴴ * ((1/2:ℝ) • lift K H) = _
    rw [Matrix.mul_smul, lift_id hu]
  have hmul' := congrArg Matrix.conjTranspose hmul
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
    star_trivial, chart_hermitian h] at hmul'
  unfold chart gram
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hmul, hmul']
  have hh : (1/2:ℝ) • H + (1/2:ℝ) • H = H := by rw [← add_smul]; norm_num
  rw [← add_assoc, add_assoc (Kᴴ * K), hh]

theorem chart_smooth (K : CMatrix I) : ContDiff ℝ 1 (chart K) :=
  (contDiff_const.add contDiff_id).add ((gram_smooth I).comp (halfLift K).contDiff)

theorem chart_diff (K : CMatrix I) :
    HasFDerivAt (chart K) (ContinuousLinearEquiv.refl ℝ (CMatrix I)).toContinuousLinearMap 0 := by
  have h := ((hasFDerivAt_id (0:CMatrix I)).const_add (gram K)).add
    ((gram_diff ((halfLift K) 0)).hasFDerivAt.comp 0 (halfLift K).hasFDerivAt)
  have hz : fderiv ℝ gram (0:CMatrix I) = 0 := by
    ext H i j
    simp [gram_real]
  simp only [map_zero, hz, ContinuousLinearMap.zero_comp, add_zero] at h
  exact h

theorem smooth_section (hu : IsUnit K) :
    ∃ s : CMatrix I → CMatrix I, ContDiffAt ℝ 1 s (gram K) ∧ s (gram K) = K ∧
      ∀ᶠ Y in 𝓝 (gram K), Yᴴ = Y → gram (s Y) = Y := by
  have hc := (chart_smooth K).contDiffAt (x := 0)
  have hd := chart_diff K
  let g := hc.localInverse hd one_ne_zero
  have hg : ContDiffAt ℝ 1 g (gram K) := by
    rw [← chart_zero K]; exact hc.to_localInverse hd one_ne_zero
  have hg0 : g (gram K) = 0 := by
    rw [← chart_zero K]; exact hc.localInverse_apply_image hd one_ne_zero
  have hginv : ∀ᶠ Y in 𝓝 (gram K), chart K (g Y) = Y := by
    rw [← chart_zero K]; exact (hc.hasStrictFDerivAt' hd one_ne_zero).eventually_right_inverse
  refine ⟨fun Y => K + halfLift K (g Y), contDiffAt_const.add
    ((halfLift K).contDiff.contDiffAt.comp _ hg), by simp only [hg0, map_zero, add_zero], ?_⟩
  filter_upwards [hginv] with Y hY hh
  exact (chart_factor hu (H := g Y) (by rwa [hY])).trans hY

end QuantumSwitch.Accuracy.Score.Wirtinger
