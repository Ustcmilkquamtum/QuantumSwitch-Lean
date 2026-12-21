import Accuracy.Optimal.Shared.Calibration.Concentration

/-!
# Lipschitz concentration on a high-probability subset

A one-sided integral bound guarantees enough mass close to the mean.
All distances used in separation are then between good rotations.
-/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration

section Bounds

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {D r : ℝ}

theorem mean_lower_mass {f : X → ℝ} (hi : Integrable f μ) (hf : ∀ x, |f x| ≤ D)
    (hm : Measurable f) :
    r ≤ μ.real {x | f x ≤ (∫ y, f y ∂μ) + r} * (2*D+r) := by
  let u := ∫ y, f y ∂μ
  let E := {x | f x ≤ u+r}
  have he : MeasurableSet E := measurableSet_le hm measurable_const
  have hu : u ≤ D := (integral_mono hi (integrable_const D)
    (fun x => (le_abs_self _).trans (hf x))).trans_eq (by simp)
  have h : ∀ x, u+r-f x ≤ E.indicator (fun _ => 2*D+r) x := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      linarith [(abs_le.mp (hf x)).1]
    · rw [Set.indicator_of_notMem hx]
      exact sub_nonpos.mpr (le_of_not_ge hx)
  have h₁ : Integrable (fun x => u+r-f x) μ := (integrable_const _).sub hi
  have h₂ : Integrable (E.indicator (fun _ => 2*D+r)) μ := (integrable_const _).indicator he
  have h₃ := integral_mono h₁ h₂ h
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_indicator he,setIntegral_const,smul_eq_mul] at h₃
  exact (show r = u+r-(∫ x, f x ∂μ) by unfold u; ring).trans_le h₃

theorem loss_good {A E Ω : Set X} {c : ℝ} (he : μ.real A * μ.real (E ∩ Ω) ≤ c) :
    μ.real A * μ.real E ≤ c + μ.real Ωᶜ := by
  have h : μ.real E ≤ μ.real (E ∩ Ω) + μ.real Ωᶜ :=
    (measureReal_mono (show E ⊆ E ∩ Ω ∪ Ωᶜ by grind)).trans (measureReal_union_le _ _)
  refine (mul_le_mul_of_nonneg_left h measureReal_nonneg).trans ?_
  rw [mul_add]
  exact add_le_add he (mul_le_of_le_one_left measureReal_nonneg
    ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))

end Bounds

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n m : ℕ}
  {Ω : Set (Orient T n)} {D r : ℝ}

theorem centered_upper (hΩ : MeasurableSet Ω)
    {f : Orient T n → ℝ} (hf : Continuous f) (hd : 0 ≤ D) (hh : ∀ p, |f p| ≤ D)
    (hr : 0 < r) (hm : 0 < m)
    (hs : ∀ p ∈ Ω, ∀ q ∈ Ω, r ≤ |f p - f q| →
      spread n * Real.sqrt (m / (Fintype.card T:ℝ)) ≤ gap p q) :
    (draws T n).real {p | p ∈ Ω ∧ (∫ y, f y ∂draws T n) + 2*r ≤ f p} ≤
      (Real.exp (-(m:ℝ)) + (draws T n).real Ωᶜ) * (2*D+r) / r := by
  let μ := draws T n
  let u := ∫ y, f y ∂μ
  let A := {p | p ∈ Ω ∧ u + 2*r ≤ f p}
  let E := {p | f p ≤ u + r}
  have ha : MeasurableSet A := hΩ.inter (measurableSet_le measurable_const hf.measurable)
  have he : MeasurableSet E := measurableSet_le hf.measurable measurable_const
  have hg : μ.real A * μ.real (E ∩ Ω) ≤ Real.exp (-(m:ℝ)) := by
    refine separated_rate hm ha (he.inter hΩ) ?_
    rintro p ⟨hp,hp'⟩ q ⟨hq',hq⟩
    apply hs p hp q hq
    change f q ≤ u+r at hq'
    exact le_trans (by linarith : r ≤ f p-f q) (le_abs_self _)
  have hi : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj := mean_lower_mass (r:=r) hi hh hf.measurable
  rw [le_div_iff₀ hr]
  refine (mul_le_mul_of_nonneg_left hj measureReal_nonneg).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (loss_good hg) (by positivity)

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
