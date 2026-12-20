import Accuracy.Score.Polar.Target
import Accuracy.Score.Polar.Pointwise

/-! # Both score inequalities on the same flat-density experiment -/

open Matrix QIT MeasureTheory MeasureTheory.Measure QuantumSwitch.Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {p : ℝ} {A : Type} {m q : A → ℕ} (F : ∀ j, Branch I (m j) (q j)) (s : Finset A)
    {w δ α b : ℝ} {ℓ : ℕ}

theorem observed_low (ν : Measure (CMatrix I)) [IsAddHaarMeasure ν]
    {g : Herm I → ℝ} {t : ℝ} [IsProbabilityMeasure (law ν p t g)]
    (hp : 0 < p) (hq : p ≤ 1/4) (ht : 0 < t)
    (hg : ContDiff ℝ ∞ g) (hw : InWindow g) (hn : ∀ Y, 0 ≤ g Y)
    (ha : 0 ≤ α) (hF : ∀ j ∈ s, low α (Γ I (m j)) * F j = F j)
    (hℓ : ∀ j ∈ s, q j ≤ ℓ)
    (hb : ∀ K L, Test p K L → (physical F s K L).trace.re ≤ b) :
    -(2 * ℓ / (Fintype.card I : ℝ)^2 + α / p) * b ≤
      (∫ K, Wirtinger.J (Wirtinger.observed F s) K ∂law ν p t g).re := by
  let μ := law ν p t g
  have hi (j : A) (_ : j ∈ s) : Integrable (physicalMass (F j)) μ :=
    (trace_integrable (t := t) ν (F j) hp hq hg.continuous hw).re.congr
      (mass_ae (t := t) ν (F j) hp hq hg.continuous hw).symm
  have hm : ∑ j ∈ s, (∫ K, physicalMass (F j) K ∂μ) ≤ b := by
    rw [← integral_finsetSum s hi]
    refine (integral_mono_ae (integrable_finsetSum s hi) (integrable_const b) ?_).trans
      (by simp [μ])
    filter_upwards [law_support ν p t hg.continuous] with K hK
    obtain ⟨_,_,L,hL⟩ := H_interval hp hq (confined hw hK)
    have he : Lᴴ * L = 1 - Wirtinger.gram K := by rw [Wirtinger.gram,hL.complete,sub_sub_cancel]
    simpa only [physical,Matrix.trace_sum,Complex.re_sum,← Wirtinger.raw_marginal _ K L he,
      ← mass_trace _ hL] using hb K L hL
  have hj (K : CMatrix I) : Wirtinger.J (Wirtinger.observed F s) K =
      ∑ j ∈ s, Wirtinger.J (Wirtinger.raw (F j)) K :=
    Wirtinger.J_sum s (f := fun j => Wirtinger.raw (F j)) fun j _ =>
      (Wirtinger.raw_smooth (F j)).differentiable one_ne_zero _
  simp_rw [hj]
  rw [integral_finsetSum s fun j _ =>
    (physical_parts ν hp hq ht hg hw hn (Wirtinger.raw_smooth (F j))).left,Complex.re_sum]
  refine (mul_le_mul_of_nonpos_left hm
    (neg_nonpos.mpr (by positivity : 0 ≤ 2 * ℓ / (Fintype.card I : ℝ)^2 + α / p))).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj' =>
    scorelow (F := F j) ν hp hq ht hg hw hn ha (hℓ j hj') ?_
  intro K _ _
  rw [← Matrix.mul_assoc,hF j hj']

theorem obstruction (ha : 0 ≤ α) (hp : 0 < p) (hq : p ≤ 1/4)
    (hF : ∀ j ∈ s, low α (Γ I (m j)) * F j = F j) (hℓ : ∀ j ∈ s, q j ≤ ℓ)
    (hb : ∀ K L, Test p K L → (physical F s K L).trace.re ≤ b)
    (he : ∀ K L, Test p K L → traceNorm (center (physical F s K L) - prediction w L) ≤ δ) :
    w * p / 2 * (1 - 1 / (Fintype.card I : ℝ)^2) ≤ scoreCost I α p ℓ * b + 1024 * δ := by
  let ν := (Measure.addHaar : Measure (CMatrix I))
  let η := (Measure.addHaar : Measure (Herm I))
  obtain ⟨u,a,t,_,hc,hg,hg0,_,_,_,_,_,hμ,_,hs,hK,_,ht,hi,hn,hparts⟩ := score_parts ν η hp hq
  let g := density u a
  let μ := law ν p t g
  let _ : IsProbabilityMeasure (law ν p t g) := hμ
  have hk : ∀ᵐ K ∂μ, IsUnit K ∧ ∃ L, Test p K L :=
    hs.mono fun K h => ⟨(hK K h).1,(hK K h).2.2⟩
  have h₁ := observed_low F s ν hp hq hc hg (density_window u a) hg0 ha hF hℓ hb
  have h₂ := (Complex.re_le_norm _).trans
    (observed_target F s μ (score p g) ht hi (hn.trans (div_le_div_of_nonneg_right
      (by norm_num) hp.le)) hk hparts he)
  have hv : (Wirtinger.idealValue I w).re = -w * (1 - 1 / (Fintype.card I : ℝ)^2) := by
    rw [← Complex.ofReal_re (-w * (1 - 1 / (Fintype.card I : ℝ)^2))]
    push_cast
    rfl
  rw [Complex.sub_re, hv] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ hp.le
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne'] at h₃
  unfold scoreCost
  unfold μ at h₃
  linarith only [h₃, mul_le_mul_of_nonneg_left h₁ hp.le]

end QuantumSwitch.Accuracy.Score.Polar
