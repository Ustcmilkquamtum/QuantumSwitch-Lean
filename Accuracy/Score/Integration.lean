import Accuracy.Score.ScoreMatrix
import QuantumSwitch.Gaussian.Wirtinger

/-!
# Integration by parts for matrix-valued responses

All derivatives act on independent raw Gaussian coordinates. The matrix
argument Z = σ x has norm at most 1/2 on the cutoff. The normalization
σ n converts back to the dimension-normalized score in A.S2 and A.S3.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix MeasureTheory Metric QIT Gaussian
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

abbrev Response (I : Type) := (I × I → ℂ) → CMatrix I
def Smooth (R : Response I) : Prop := ∀ i j, ContDiff ℝ 1 (fun x => R x i j)

def σ (I : Type) [Fintype I] : ℝ := (32 * root I)⁻¹

def scaled (x : I × I → ℂ) : CMatrix I := (σ I : ℂ) • array x

omit [DecidableEq I] in
theorem σ_pos (I : Type) [Fintype I] [Nonempty I] : 0 < σ I := by
  unfold σ
  have := root_pos I
  positivity

omit [DecidableEq I] in
theorem σ_mul_card (I : Type) [Fintype I] [Nonempty I] :
    σ I * (Fintype.card I : ℝ) = root I / 32 := by
  unfold σ
  have h := root_pos I
  rw [show (Fintype.card I : ℝ) = root I ^ 2 from (Real.sq_sqrt (by positivity)).symm]
  field_simp

theorem scaled_le (u : Cutoff I) (x : I × I → ℂ) (hx : x ∈ tsupport u.g) :
    ‖scaled x‖ ≤ 1/2 := by
  rw [scaled, norm_smul, Complex.norm_real, Real.norm_of_nonneg (σ_pos I).le, σ]
  have h := root_pos I
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith [u.norm_le x hx]

def divergence (R : Response I) (x : I × I → ℂ) : ℂ :=
  ∑ ij : I × I, wir ij (fun y => R y ij.2 ij.1) x

def score (R : Response I) (x : I × I → ℂ) : ℝ :=
  (divergence R x).re / (σ I * Fintype.card I)

private theorem identity_sum {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset J) {f g : J → Ω → ℂ} (h : ∀ i ∈ s, MeanIdentity μ (f i) (g i)) :
    MeanIdentity μ (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  have hf := fun i hi => (h i hi).left
  have hg := fun i hi => (h i hi).right
  refine ⟨integrable_finsetSum _ hf, integrable_finsetSum _ hg, ?_⟩
  rw [integral_finsetSum _ hf, integral_finsetSum _ hg]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eq

theorem score_identity (u : Cutoff I) {R : Response I} (hR : Smooth R) :
    MeanIdentity (standard (I × I)) (fun x => u.g x * divergence R x)
      (fun x => (R x * u.densityScore x).trace) := by
  have h₁ : (fun x => u.g x * divergence R x) =
      (fun x => ∑ i : I × I, u.g x * wir i (fun y => R y i.2 i.1) x) := by
    simp only [divergence, Finset.mul_sum]
  have h₂ : (fun x => (R x * u.densityScore x).trace) =
      (fun x => ∑ i : I × I, (conj (x i)*u.g x - wir i u.g x)*R x i.2 i.1) := by
    funext x
    rw [Matrix.trace_mul_comm, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Cutoff.densityScore,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      array, Matrix.of_apply, Complex.star_def, smul_eq_mul, Cutoff.grad, mul_comm]
  rw [h₁, h₂]
  exact identity_sum _ (fun i _ => wir_ibp i u.smooth_g u.compact_g (hR i.2 i.1))

theorem score_integral (u : Cutoff I) {R : Response I} (hR : Smooth R)
    {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ x, ‖scaled x‖ ≤ 1/2 → traceNorm (R x) ≤ δ) :
    (∫ x, (u.g x * divergence R x).re ∂standard (I × I)) ≤ 16 * root I * δ := by
  have hi := score_identity u hR
  have he : (∫ x, (u.g x * divergence R x).re ∂standard (I × I)) =
      ∫ x, (R x * u.densityScore x).trace.re ∂standard (I × I) := by
    exact (integral_re hi.left).trans ((congrArg Complex.re hi.eq).trans (integral_re hi.right).symm)
  rw [he]
  refine (integral_mono hi.right.re (integrable_const (16 * root I * δ)) ?_).trans (by simp)
  intro x
  change (R x * u.densityScore x).trace.re ≤ 16 * root I * δ
  have hr := root_pos I
  by_cases hx : x ∈ tsupport u.g
  · exact (Complex.re_le_norm _).trans ((dual_bound _ _ (by positivity)
      (u.score_bound x hx)).trans (mul_le_mul_of_nonneg_left (h x (scaled_le u x hx))
        (by positivity)))
  rw [u.off x hx, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  positivity

/-- If the normalized real divergence has a uniform lower bound on the
operator ball, its size is controlled by the trace norm there. -/
theorem score_bound {R : Response I} (hR : Smooth R) {δ d : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x, ‖scaled x‖ ≤ 1/2 → traceNorm (R x) ≤ δ)
    (hb : ∀ x, ‖scaled x‖ ≤ 1/2 → d ≤ score R x) :
    d ≤ 1024 * δ := by
  by_cases hp : d ≤ 0
  · exact hp.trans (by positivity)
  have hp' : 0 < d := lt_of_not_ge hp
  obtain ⟨u⟩ := cutoff_exists I
  have hr := root_pos I
  have he : d * (root I / 32) * (1/2) ≤ 16 * root I * δ := by
    refine (mul_le_mul_of_nonneg_left u.mass (by positivity : 0 ≤ d * (root I / 32))).trans ?_
    rw [← integral_const_mul]
    refine (integral_mono (u.integrable.const_mul _) (score_identity u hR).left.re ?_).trans
      (score_integral u hR hd h)
    intro x
    change d * (root I / 32) * u.F (array x) ≤ (u.g x * divergence R x).re
    rw [Cutoff.g, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm (u.F _)]
    by_cases hx : x ∈ tsupport u.g
    · have h' := hb x (scaled_le u x hx)
      rw [score, σ_mul_card, le_div_iff₀ (by positivity)] at h'
      exact mul_le_mul_of_nonneg_right h' (u.bounds _).1
    have hz : u.F (array x) = 0 := Complex.ofReal_eq_zero.mp
      ((notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds)
    simp [hz]
  exact (mul_le_mul_iff_left₀ hr).mp (by linarith)

end QuantumSwitch.Accuracy.Score
