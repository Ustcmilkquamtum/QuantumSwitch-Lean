import Accuracy.Score.Wirtinger.Error

/-!
# Re-derivation of the score obstruction using the physical J

The constants and quantifiers of Score.obstruction are unchanged.
-/

open Matrix QIT QuantumSwitch.Gaussian MeasureTheory QuantumSwitch.Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {A : Type} {m q : A → ℕ} (u : Cutoff I) (H : ∀ j, Branch I (m j) (q j)) (s : Finset A)
  {p : ℝ} {x : Raw I} {w δ α b : ℝ} {ℓ : ℕ}

theorem family_low (ha : 0 ≤ α) (hp : 0 < p) (hq : p ≤ 1/4)
    (hH : ∀ j ∈ s, low α (Γ I (m j)) * H j = H j)
    (hℓ : ∀ j ∈ s, q j ≤ ℓ)
    (hb : ∀ K L, Test p K L → (physical H s K L).trace.re ≤ b) :
    -(2 * ℓ / (Fintype.card I : ℝ)^2 + α / p) * b ≤ (functional u H s p).re := by
  let a := -(2 * ℓ / (Fintype.card I : ℝ)^2 + α / p) * b
  have h (x : Raw I) (hx : ‖scaled x‖ ≤ 1/2) : a ≤ (integrand H s p x).re := by
    have hh := (centered_score_sum (s := s) (f := fun j => meanResponse (H j) p)
      (fun j _ => meanResponse_smooth (H j) p) (fun j hj =>
        meanResponse_bound (hH j hj) ha hp hq (hℓ j hj) hx)).trans
        (mul_le_mul_of_nonneg_left (response_mass H s hp hq hb hx)
          (scoreCost_nonneg I ha hp.le ℓ))
    have he := family_score H s hp hq hx
    unfold response at he
    rw [he, scoreCost] at hh
    apply le_of_mul_le_mul_left _ (half_pos hp)
    unfold a
    linarith only [hh]
  have hi := (family_parts u H s hp hq).left
  have hbound : a * Z u ≤ (functional u H s p).re * Z u := by
    have hl : (functional u H s p).re * Z u =
        ∫ x, (u.g x * integrand H s p x).re ∂standard (I × I) := by
      refine Eq.trans ?_ (integral_re hi).symm
      change _ = (∫ x, u.g x * integrand H s p x ∂standard (I × I)).re
      rw [← unscaled_eq, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    rw [hl, Z, ← integral_const_mul]
    apply integral_mono (u.integrable.const_mul a) hi.re
    intro x
    change a * u.F (array x) ≤ (u.g x * integrand H s p x).re
    by_cases hx : x ∈ tsupport u.g
    · rw [Cutoff.g, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        mul_comm a]
      exact mul_le_mul_of_nonneg_left (h x (scaled_le u x hx)) (u.bounds _).1
    have hz : u.g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    rw [hz, zero_mul, Complex.zero_re, show u.F (array x) = 0 from Complex.ofReal_eq_zero.mp hz,
      mul_zero]
  exact le_of_mul_le_mul_right hbound (Z_pos u)

theorem obstruction (ha : 0 ≤ α) (hp : 0 < p) (hq : p ≤ 1/4)
    (hH : ∀ j ∈ s, low α (Γ I (m j)) * H j = H j)
    (hℓ : ∀ j ∈ s, q j ≤ ℓ)
    (hb : ∀ K L, Test p K L → (physical H s K L).trace.re ≤ b)
    (he : ∀ K L, Test p K L → traceNorm (center (physical H s K L) - prediction w L) ≤ δ) :
    w * p / 2 * (1 - 1 / (Fintype.card I : ℝ)^2) ≤ scoreCost I α p ℓ * b + 1024 * δ := by
  obtain ⟨v⟩ := cutoff_exists I
  have h₁ := family_low v H s ha hp hq hH hℓ hb
  have h₂ := (Complex.re_le_norm _).trans (target_error v H s hp hq he)
  have hi : (idealValue I w).re = -w * (1 - 1 / (Fintype.card I : ℝ)^2) := by
    rw [← Complex.ofReal_re (-w * (1 - 1 / (Fintype.card I : ℝ)^2))]
    push_cast
    rfl
  rw [Complex.sub_re, hi] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ hp.le
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne'] at h₃
  unfold scoreCost
  linarith only [h₃, mul_le_mul_of_nonneg_left h₁ hp.le]

end QuantumSwitch.Accuracy.Score.Wirtinger
