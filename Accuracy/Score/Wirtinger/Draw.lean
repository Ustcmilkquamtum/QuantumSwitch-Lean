import Accuracy.Score.Wirtinger.Law
import Accuracy.Score.Wirtinger.Parts
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # A compactly supported draw of a physical success matrix -/

open Matrix QIT Filter MeasureTheory QuantumSwitch.Gaussian Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (u : Cutoff I) {p : ℝ}

abbrev Sample (I : Type) [Fintype I] [DecidableEq I] := Raw I × Orbit I

def joint : Measure (Sample I) := (law u).prod unitaryHaarMeasure

instance joint_probability : IsProbabilityMeasure (joint u) := by
  unfold joint
  infer_instance

def region : Set (Sample I) := tsupport u.g ×ˢ Set.univ

theorem region_compact : IsCompact (region u) := u.compact_g.prod isCompact_univ

theorem region_full : ∀ᵐ ω ∂joint u, ω ∈ region u := by
  have h : ∀ᵐ ω ∂(law u).prod (unitaryHaarMeasure (a := I)), ω.1 ∈ tsupport u.g :=
    Measure.quasiMeasurePreserving_fst.ae (law_support u)
  exact h.mono fun ω hω => ⟨hω, Set.mem_univ _⟩

def sample (p : ℝ) (ω : Sample I) : CMatrix I := point p ω.1 ω.2

def draw (p : ℝ) : Sample I → CMatrix I := by
  classical
  exact (region u).piecewise (sample p) (fun _ => 1)

theorem draw_eq (p : ℝ) {ω : Sample I} (hω : ω ∈ region u) :
    draw u p ω = sample p ω := by
  classical
  simp [draw,hω]

theorem draw_unit (hp : 0 < p) (hq : p ≤ 1/4) (ω : Sample I) : IsUnit (draw u p ω) := by
  classical
  by_cases hω : ω ∈ region u
  · rw [draw_eq u p hω]
    exact point_unit u hp hq hω.1 _
  simp [draw, hω]

theorem sample_continuous (hp : 0 < p) (hq : p ≤ 1/4) :
    ContinuousOn (sample p) (region u) := by
  have hs : Continuous (success (I := I) p) := continuous_iff_continuousAt.mpr
    fun x => (success_diff p x).continuousAt
  have hg : ContinuousOn (seed p) (tsupport u.g) := by
    apply CFC.continuousOn_sqrt.comp hs.continuousOn
    exact fun x hx => (success_posDef hp.le hq (scaled_le u x hx)).posSemidef.nonneg
  exact ((act_continuous I).comp continuous_snd).continuousOn.clm_apply
    (hg.comp continuous_fst.continuousOn fun _ h => h.1)

theorem sample_unit (hp : 0 < p) (hq : p ≤ 1/4) :
    MapsTo (sample p) (region u) {K : CMatrix I | IsUnit K} :=
  fun _ hω => point_unit u hp hq hω.1 _

theorem bounded_draw {E : Type} [NormedAddCommGroup E] {f : CMatrix I → E}
    (hp : 0 < p) (hq : p ≤ 1/4) (hf : ContinuousOn f {K | IsUnit K}) :
    ∃ b : ℝ, ∀ᵐ ω ∂joint u, ‖f (draw u p ω)‖ ≤ b := by
  obtain ⟨b,hb⟩ := (region_compact u).exists_bound_of_continuousOn
    (hf.comp (sample_continuous u hp hq) (sample_unit u hp hq))
  exact ⟨b, (region_full u).mono fun ω hω => by rw [draw_eq u p hω]; exact hb ω hω⟩

theorem joint_integral (z : Sample I → ℂ) (h : Integrable z (joint u)) :
    (∫ ω, z ω ∂joint u) =
      (∫ x, u.g x * ∫ U, z (x,U) ∂unitaryHaarMeasure ∂standard (I × I)) / (Z u:ℂ) := by
  rw [joint, integral_prod _ h]
  exact law_integral u _

theorem joint_S (hp : 0 < p) : Integrable (fun ω : Sample I => S u p ω.1) (joint u) :=
  (S_law u hp).comp_fst _

theorem joint_S_norm (hp : 0 < p) :
    (∫ ω, ‖S u p ω.1‖ ∂joint u) ≤ 4096 / p := by
  rw [joint, integral_fun_fst (fun x => ‖S u p x‖), probReal_univ, one_smul]
  exact S_law_norm u hp

variable [MeasurableSpace (CMatrix I)] [BorelSpace (CMatrix I)]

theorem draw_measurable (hp : 0 < p) (hq : p ≤ 1/4) : Measurable (draw u p) := by
  classical
  exact (sample_continuous u hp hq).measurable_piecewise continuousOn_const
    (region_compact u).measurableSet

end QuantumSwitch.Accuracy.Score.Wirtinger
