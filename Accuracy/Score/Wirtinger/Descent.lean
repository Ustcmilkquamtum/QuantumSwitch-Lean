import Accuracy.Score.Wirtinger.LocalInverse

/-!
# Smooth descent of Haar averages

Left-unitary orbits of invertible matrices agree with the fibers of
the Gram map. A local section consequently gives smooth dependence on
the Gram for every continuously differentiable response.
-/

open Matrix QIT Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {f : CMatrix I → CMatrix I} {K W : CMatrix I}

theorem continuous_average {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : CMatrix I → Orbit I → E) (hg : Continuous g.uncurry) :
    Continuous (fun K => ∫ U, g K U ∂unitaryHaarMeasure) := by
  have h := continuous_parametric_integral_of_continuous (μ := unitaryHaarMeasure)
    (E := E) (f := g) hg isCompact_univ
  simpa only [setIntegral_univ] using h

theorem average_smooth (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (average f) := by
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨_, ?_, average_diff hf⟩
  apply continuous_average (E := Jac I) (jac f)
  exact jac_continuous hf

omit [Nonempty I] in
theorem same_orbit (hk : IsUnit K) (h : gram W = gram K) : ∃ U : Orbit I, W = act U K := by
  let V := W * K⁻¹
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hk
  have hV : V*K = W := by
    unfold V
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have hh : Vᴴ * V = 1 := by
    apply (show IsUnit Kᴴ from hk.star).mul_right_inj.mp
    apply hk.mul_left_inj.mp
    rw [Matrix.mul_one, ← Matrix.mul_assoc Kᴴ, ← Matrix.conjTranspose_mul,
      Matrix.mul_assoc, hV]
    exact h
  have hm : Vᵀ ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      ← Matrix.transpose_mul, hh, Matrix.transpose_one]
  refine ⟨⟨_,hm⟩, ?_⟩
  change W = Vᵀᵀ * K
  rw [Matrix.transpose_transpose, hV]

theorem average_congr (f : CMatrix I → CMatrix I) (hk : IsUnit K) (h : gram W = gram K) :
    average f W = average f K := by
  obtain ⟨V,rfl⟩ := same_orbit hk h
  have hV (U : Orbit I) : act U (act V K) = act (V*U) K := by
    simp only [act_apply]
    change _ = (V.val * U.val)ᵀ * K
    rw [Matrix.transpose_mul, Matrix.mul_assoc]
  unfold average
  simp_rw [hV]
  exact integral_mul_left_eq_self (μ := unitaryHaarMeasure) (fun U : Orbit I => f (act U K)) V

theorem local_average (hf : ContDiff ℝ 1 f) (hk : IsUnit K) :
    ∃ G : CMatrix I → CMatrix I, ContDiffAt ℝ 1 G (gram K) ∧
      ∀ᶠ Y in 𝓝 (gram K), ∀ W, gram W = Y → average f W = G Y := by
  obtain ⟨s, hs, hs₀, hsec⟩ := smooth_section hk
  refine ⟨average f ∘ s, (average_smooth hf).contDiffAt.comp _ hs, ?_⟩
  have ho : ∀ᶠ Y in 𝓝 (gram K), IsUnit (s Y) :=
    hs.continuousAt.eventually (Units.isOpen.eventually_mem (by
      change IsUnit (s (gram K)); rwa [hs₀]))
  filter_upwards [hsec, ho] with Y hY hU W hW
  exact average_congr f hU (hW.trans (hY (hW ▸ gram_hermitian W)).symm)

theorem local_average_D (hf : ContDiff ℝ 1 f) (hk : IsUnit K) :
    ∃ G : CMatrix I → CMatrix I, ContDiffAt ℝ 1 G (gram K) ∧
      (∀ᶠ Y in 𝓝 (gram K), ∀ W, gram W = Y → average f W = G Y) ∧
      J (average f) K = J (G ∘ gram) K := by
  obtain ⟨G, hG, h⟩ := local_average hf hk
  refine ⟨G, hG, h, ?_⟩
  have he : average f =ᶠ[𝓝 K] G ∘ gram := by
    filter_upwards [(gram_diff K).continuousAt.eventually h] with W hW
    exact hW W rfl
  rw [← pairing_eq, ← pairing_eq, he.fderiv_eq]

end QuantumSwitch.Accuracy.Score.Wirtinger
