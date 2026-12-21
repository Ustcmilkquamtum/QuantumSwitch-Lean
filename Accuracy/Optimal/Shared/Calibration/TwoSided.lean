import Accuracy.Optimal.Shared.Calibration.Centered

/-! # Two-sided concentration for complex tests -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n m : ℕ}
  {Ω : Set (Orient T n)} {D r : ℝ}

theorem centered_abs (hΩ : MeasurableSet Ω)
    {f : Orient T n → ℝ} (hf : Continuous f) (hd : 0 ≤ D) (hh : ∀ p, |f p| ≤ D)
    (hr : 0 < r) (hm : 0 < m)
    (hs : ∀ p ∈ Ω, ∀ q ∈ Ω, r ≤ |f p - f q| →
      spread n * Real.sqrt (m / (Fintype.card T:ℝ)) ≤ gap p q) :
    (draws T n).real {p | p ∈ Ω ∧ 2*r ≤ |f p - (∫ y, f y ∂draws T n)|} ≤
      2 * ((Real.exp (-(m:ℝ)) + (draws T n).real Ωᶜ) * (2*D+r) / r) := by
  have h₁ := centered_upper hΩ hf hd hh hr hm hs
  have h₂ := centered_upper hΩ (f:=fun p => -f p) hf.neg hd (fun p => by simpa using hh p) hr hm
    (fun p hp q hq h => hs p hp q hq (by rwa [neg_sub_neg,abs_sub_comm] at h))
  simp only [integral_neg] at h₂
  refine (measureReal_mono ?_).trans
    (((measureReal_union_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring))
  rintro p ⟨hp,h⟩
  rcases le_abs.mp h with h|h
  · exact Or.inl ⟨hp,by linarith⟩
  · exact Or.inr ⟨hp,by linarith⟩

theorem centered_norm (hΩ : MeasurableSet Ω)
    {f : Orient T n → ℂ} (hf : Continuous f) (hd : 0 ≤ D) (hh : ∀ p, ‖f p‖ ≤ D)
    (hr : 0 < r) (hm : 0 < m)
    (hs : ∀ p ∈ Ω, ∀ q ∈ Ω, r ≤ ‖f p - f q‖ →
      spread n * Real.sqrt (m / (Fintype.card T:ℝ)) ≤ gap p q) :
    (draws T n).real {p | p ∈ Ω ∧ 4*r ≤ ‖f p - (∫ y, f y ∂draws T n)‖} ≤
      4 * ((Real.exp (-(m:ℝ)) + (draws T n).real Ωᶜ) * (2*D+r) / r) := by
  have h₁ := centered_abs hΩ (f:=fun p => (f p).re) (Complex.continuous_re.comp hf) hd (fun p => (Complex.abs_re_le_norm _).trans (hh p))
    hr hm (fun p hp q hq h => hs p hp q hq
      (h.trans (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _)))
  have h₂ := centered_abs hΩ (f:=fun p => (f p).im) (Complex.continuous_im.comp hf) hd (fun p => (Complex.abs_im_le_norm _).trans (hh p))
    hr hm (fun p hp q hq h => hs p hp q hq
      (h.trans (by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _)))
  have hi : Integrable f (draws T n) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show (∫ y, (f y).re ∂draws T n) = (∫ y, f y ∂draws T n).re from integral_re hi] at h₁
  rw [show (∫ y, (f y).im ∂draws T n) = (∫ y, f y ∂draws T n).im from integral_im hi] at h₂
  refine (measureReal_mono ?_).trans
    (((measureReal_union_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring))
  rintro p ⟨hp,h⟩
  have h' := h.trans (Complex.norm_le_abs_re_add_abs_im _)
  rw [Complex.sub_re,Complex.sub_im] at h'
  simp only [Set.mem_union,Set.mem_ofPred_eq,hp,true_and]
  by_cases h₃ : 2*r ≤ |(f p).re - (∫ y, f y ∂draws T n).re|
  · exact Or.inl h₃
  · exact Or.inr (by linarith)

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
