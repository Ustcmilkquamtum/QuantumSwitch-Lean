import Accuracy.Optimal.Shared.Calibration.Expectation

/-! # Controlling the diagonal scalar without restricting the mean -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n : ℕ} [NeZero k] [NeZero n] {c : ℝ} {P : Cuts k n} {Ω : Set (Orient (Pair k) n)}

theorem mean_bound (hΩ : MeasurableSet Ω) (h : ∀ p ∈ Ω, Robust c p)
    (hb : (draws (Pair k) n).real Ωᶜ ≤ Real.exp (-(k:ℝ)))
    (hP : Admissible c P) (a d : Fin n) : ‖responseMean P a d‖ ≤ 3 := by
  let μ := draws (Pair k) n
  let f := response P a d
  let g := Ωᶜ.indicator (fun _ => (k:ℝ))
  have hf : Integrable f μ := response_integrable hP a d
  have hg : Integrable g μ := (integrable_const _).indicator hΩ.compl
  have hi : (∫ p, g p ∂μ) ≤ 1 := by
    rw [show g = Ωᶜ.indicator (fun _ => (k:ℝ)) from rfl,integral_indicator hΩ.compl,
      setIntegral_const,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    linarith [Real.add_one_le_exp (k:ℝ)]
  have he (p) : ‖f p‖ ≤ 2 + g p := by
    refine (response_le hP a d p).trans ?_
    by_cases hp : p ∈ Ω
    · simpa [g,hp] using resolvent_small (h p hp) hP
    simp only [g,Set.indicator_of_mem (show p ∈ Ωᶜ from hp)]
    exact (resolvent_norm p hP).trans (by linarith)
  refine (norm_integral_le_integral_norm f (μ:=μ)).trans
    ((integral_mono hf.norm ((integrable_const _).add hg) he).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hg,integral_const,probReal_univ,one_smul]
  linarith

theorem scalar_mean (hΩ : MeasurableSet Ω) (h : ∀ p ∈ Ω, Robust c p)
    (hb : (draws (Pair k) n).real Ωᶜ ≤ Real.exp (-(k:ℝ))) (hP : Admissible c P) :
    ∃ t : Fin n → ℂ, (∀ a, ‖t a‖ ≤ 3) ∧
      ∀ a d, responseMean P a d = if a = d then t a • mask P a else 0 := by
  choose t ht hu using mean_scalar hP
  refine ⟨t,fun a => (hu a).trans (mean_bound hΩ h hb hP a a),?_⟩
  intro a d
  by_cases had : a = d
  · subst d
    rw [ite_eq_left rfl,ht]
  rw [ite_eq_right had,mean_zero hP had]

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
