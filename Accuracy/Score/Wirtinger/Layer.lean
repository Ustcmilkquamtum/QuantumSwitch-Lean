import Accuracy.Score.Wirtinger.Parts

/-!
# A second cutoff inside the positive Gram region

The second cutoff equals one in a neighborhood of the support of g.
It localizes auxiliary smooth functions before integration by parts.
-/

open Matrix QIT Filter QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {p : ℝ} {x : Raw I} (u : Cutoff I)

def layer (x : Raw I) := u.g ((1/2:ℝ) • x)

theorem layer_smooth : ContDiff ℝ 1 (layer u) :=
  u.smooth_g.comp ((1/2:ℝ) • ContinuousLinearMap.id ℝ (Raw I)).contDiff

omit [Nonempty I] in
theorem half_norm (x : Raw I) : ‖array ((1/2:ℝ) • x)‖ = 1/2 * ‖array x‖ := by
  rw [← reshape_apply, map_smul, norm_smul, Real.norm_of_nonneg (by norm_num), reshape_apply]

theorem layer_one (hx : x ∈ tsupport u.g) : ∀ᶠ y in 𝓝 x, layer u y = 1 := by
  have h : ‖array x‖ < 16 * root I := by linarith [u.norm_le x hx, root_pos I]
  have ht : ∀ᶠ y in 𝓝 x, ‖array y‖ < 16 * root I :=
    (isOpen_lt (reshape I).continuous.norm continuous_const).eventually_mem h
  filter_upwards [ht] with y hy
  rw [layer, Cutoff.g, u.plateau _ (by rw [half_norm]; linarith), Complex.ofReal_one]

theorem layer_zero (hx : 32 * root I ≤ ‖array x‖) : ∀ᶠ y in 𝓝 x, layer u y = 0 := by
  have h : 28 * root I < ‖array x‖ := by linarith [root_pos I]
  have ht : ∀ᶠ y in 𝓝 x, 28 * root I < ‖array y‖ :=
    (isOpen_lt continuous_const (reshape I).continuous.norm).eventually_mem h
  filter_upwards [ht] with y hy
  have ho : (1/2:ℝ) • y ∉ tsupport u.g := by
    intro hh
    have hm := u.norm_le _ hh
    rw [half_norm] at hm
    linarith
  exact (notMem_tsupport_iff_eventuallyEq.mp ho).eq_of_nhds

omit [Nonempty I] in
theorem wide_bound (hp : 0 < p) (hq : p ≤ 1/4) (hx : ‖scaled x‖ ≤ 1) :
    (success p x).PosDef := by
  have hnorm : ‖(1/2:ℝ) • (scaled x + (scaled x)ᴴ)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h := norm_add_le (scaled x) (scaled x)ᴴ
    rw [l2_opNorm_conjTranspose] at h
    linarith
  have hherm : ((1/2:ℝ) • (scaled x + (scaled x)ᴴ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_add,
      conjTranspose_conjTranspose, add_comm]
  have hle := smul_le_smul_of_nonneg_left (interval hherm hnorm).2
    (by norm_num : (0:ℝ) ≤ 2)
  rw [smul_smul, show (2:ℝ)*(1/2) = 1 by norm_num, one_smul] at hle
  refine positive_definite (by norm_num : (0:ℝ)<1/4) ?_
  rw [success, le_sub_iff_add_le, erasure_real]
  have ht := smul_le_smul_of_nonneg_left
    (add_le_add_right hle ((3:ℝ) • (1:CMatrix I))) (half_pos hp).le
  refine (add_le_add_right ht _).trans ?_
  rw [← add_smul, smul_smul, ← add_smul]
  simpa using smul_le_smul_of_nonneg_right (by linarith : 1/4 + p/2 * (3+2) ≤ 1)
    (zero_le_one' (CMatrix I))

theorem wide_seed (hp : 0 < p) (hq : p ≤ 1/4) (hx : ‖array x‖ < 32 * root I) :
    gram (seed p x) = success p x ∧ IsUnit (seed p x) := by
  have hn : ‖scaled x‖ ≤ 1 := by
    rw [scaled, norm_smul, Complex.norm_real, Real.norm_of_nonneg (σ_pos I).le, σ,
      inv_mul_le_iff₀ (by have := root_pos I; positivity), mul_one]
    exact hx.le
  have hd := wide_bound hp hq hn
  have hg : gram (seed p x) = success p x := by
    rw [gram, seed, sqrt_adjoint, CFC.sqrt_mul_sqrt_self _ hd.posSemidef.nonneg]
  exact ⟨hg, gram_unit (hg.symm ▸ hd.isUnit)⟩

end QuantumSwitch.Accuracy.Score.Wirtinger
