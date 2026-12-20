import Accuracy.Score.Wirtinger.Layer
import Accuracy.Score.Wirtinger.Descent

/-! # A globally smooth auxiliary response agreeing with the physical test on the support -/

open Matrix QIT Filter QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {f G : CMatrix I → CMatrix I} {p : ℝ} {x : Raw I} (u : Cutoff I)

def localized (f : CMatrix I → CMatrix I) (p : ℝ) (x : Raw I) : CMatrix I :=
  layer u x • average f (seed p x)

theorem physical_local (hp : 0 < p) (hq : p ≤ 1/4) (hx : ‖array x‖ < 32 * root I)
    (hG : ∀ᶠ Y in 𝓝 (gram (seed p x)), ∀ W, gram W = Y → average f W = G Y) :
    ∀ᶠ y in 𝓝 x, average f (seed p y) = G (success p y) := by
  rw [(wide_seed hp hq hx).1] at hG
  have hn : ∀ᶠ y in 𝓝 x, ‖array y‖ < 32 * root I :=
    (isOpen_lt (reshape I).continuous.norm continuous_const).eventually_mem hx
  filter_upwards [hn, (success_diff p x).continuousAt.eventually hG] with y hy he
  exact he _ (wide_seed hp hq hy).1

theorem localized_smooth (hf : ContDiff ℝ 1 f) (hp : 0 < p) (hq : p ≤ 1/4) :
    ContDiff ℝ 1 (localized u f p) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖array x‖ < 32 * root I
  · obtain ⟨G, hG, he⟩ := local_average hf (wide_seed hp hq hx).2
    rw [(wide_seed hp hq hx).1] at hG
    have hs : ContDiff ℝ 1 (success (I := I) p) := by
      rw [success_affine]
      exact contDiff_const.add (slope I p).contDiff
    apply ((layer_smooth u).contDiffAt.smul (hG.comp x hs.contDiffAt)).congr_of_eventuallyEq
    filter_upwards [physical_local hp hq hx he] with y hy
    change localized u f p y = layer u y • G (success p y)
    rw [localized, hy]
  apply (contDiffAt_const (c := (0:CMatrix I))).congr_of_eventuallyEq
  filter_upwards [layer_zero u (not_lt.mp hx)] with y hy
  rw [localized, hy, zero_smul]

theorem localized_agrees (f : CMatrix I → CMatrix I) (p : ℝ) (hx : x ∈ tsupport u.g) :
    localized u f p x = average f (seed p x) := by
  rw [localized, (layer_one u hx).self_of_nhds, one_smul]

theorem local_jet (hf : ContDiff ℝ 1 f) (hp : 0 < p) (hq : p ≤ 1/4)
    (hx : x ∈ tsupport u.g) (hG : ContDiffAt ℝ 1 G (gram (seed p x)))
    (he : ∀ᶠ Y in 𝓝 (gram (seed p x)), ∀ W, gram W = Y → average f W = G Y) :
    Jet x (localized u f p) (fun i j => ((-p:ℂ)/2) •
      D (G ∘ gram) (seed p x) (lift (seed p x) (elementary i j))) := by
  have hx' := scaled_le u x hx
  have hwide : ‖array x‖ < 32 * root I := by linarith [u.norm_le x hx, root_pos I]
  constructor
  · intro a b
    exact (entry a b).contDiff.comp (localized_smooth u hf hp hq)
  intro i j a b
  have hh : (fun y => localized u f p y a b) =ᶠ[𝓝 x] (fun y => G (success p y) a b) := by
    filter_upwards [physical_local hp hq hwide he, layer_one u hx] with y hy h1
    rw [localized, h1, one_smul, hy]
  have hw := through_gram (hG.differentiableAt (by simp))
    (seed_gram hp hq hx') (seed_unit hp hq hx') i j a b
  rw [wir, hh.fderiv_eq]
  exact hw

theorem localized_divergence (hf : ContDiff ℝ 1 f) (hp : 0 < p) (hq : p ≤ 1/4)
    (hx : x ∈ tsupport u.g) :
    divergence (fun y => center (localized u f p y)) x =
      (σ I:ℂ) * ((-p:ℂ)/2) * (Fintype.card I : ℂ) * J (average f) (seed p x) := by
  obtain ⟨G, hG, he, hj⟩ := local_average_D hf (seed_unit hp hq (scaled_le u x hx))
  have h := (local_jet u hf hp hq hx hG he).center
  rw [divergence, Fintype.sum_prod_type, hj, J_center, mul_assoc _ (Fintype.card I : ℂ),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  simp only [h.diff, center_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end QuantumSwitch.Accuracy.Score.Wirtinger
