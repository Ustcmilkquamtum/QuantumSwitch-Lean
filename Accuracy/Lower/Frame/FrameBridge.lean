import Accuracy.Lower.Frame.Cubic
import Accuracy.Lower.QubitBound

/-!
# Dimension-uniform lower bounds from the frame experiment

The high-dimensional argument uses k = floor(d/6). Finitely many
small dimensions are covered by the independent mixed qubit bound.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

def FixedQuarter : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ T : Register, d₀ ≤ Fintype.card T →
    ∀ {M N : ℕ} (C : SwitchCircuit T M N), C.Simulates (1/4) →
      c * (Fintype.card T : ℝ)^2 ≤ ((M+N : ℕ) : ℝ)

def CubicResult : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1/4 →
    ∀ {M N : ℕ} (C : SwitchCircuit (.dim d) M N), C.Simulates ε →
      c * (d : ℝ)^2 ≤ ((M+N : ℕ) : ℝ) ∧
      c * (d : ℝ)^4 ≤ ((M+N : ℕ) : ℝ)^3 * ε

private theorem bounded_dimension {d M N D : ℕ} (hd : 2 ≤ d) (hb : d ≤ D)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/4) {C : SwitchCircuit (.dim d) M N}
    (h : C.Simulates ε) :
    ((D : ℝ)^2)⁻¹ * (d : ℝ)^2 ≤ ((M+N : ℕ) : ℝ) ∧
    qubitConstant / (D : ℝ)^4 * (d : ℝ)^4 ≤ ((M+N : ℕ) : ℝ)^3 * ε := by
  have hD : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hq := mixed_response_lower hd h hε.le he
  have hp := qubitConstant_pos
  have hh : 1 ≤ M + N := by
    by_contra! h0
    have hm : M = 0 := by omega
    simp [hm] at hq
    exact hp.not_ge hq
  have hdD : (d : ℝ) ≤ D := by exact_mod_cast hb
  constructor
  · calc
      _ ≤ ((D : ℝ)^2)⁻¹ * (D : ℝ)^2 := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
      _ ≤ _ := by exact_mod_cast hh
  · calc
      _ ≤ qubitConstant / (D : ℝ)^4 * (D : ℝ)^4 := by gcongr
      _ = qubitConstant := div_mul_cancel₀ _ (by positivity)
      _ ≤ _ := hq
      _ ≤ ((M : ℝ)+N)^3 * ε := by
        rw [pow_succ,sq]
        gcongr <;> simp
      _ = _ := by rw [Nat.cast_add]

theorem of_samples (samples : Samples) (fixed : FixedQuarter) : CubicResult := by
  obtain ⟨K,b,k₀,hK,hb,law⟩ := samples
  obtain ⟨c,hc,d₀,hfixed⟩ := fixed
  let D := d₀ + 6 * (k₀ + 1)
  have hD : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by unfold D; omega)
  let a := min (min c (largeConstant c K b)) (min ((D : ℝ)^2)⁻¹ (qubitConstant / (D : ℝ)^4))
  have ha : 0 < a := by
    have hl := largeConstant_pos hc hK hb
    have hp := qubitConstant_pos
    unfold a
    positivity
  refine ⟨a,ha,?_⟩
  intro d hd ε hε he M N C h
  by_cases ht : d ≤ D
  · obtain ⟨h₀,h₁⟩ := bounded_dimension hd ht hε he h
    have hh : a ≤ min ((D : ℝ)^2)⁻¹ (qubitConstant / (D : ℝ)^4) := min_le_right _ _
    exact ⟨(mul_le_mul_of_nonneg_right (hh.trans (min_le_left _ _)) (by positivity)).trans h₀,
      (mul_le_mul_of_nonneg_right (hh.trans (min_le_right _ _)) (by positivity)).trans h₁⟩
  · let k := d / 6
    have hk : k₀ ≤ k ∧ 0 < k ∧ 6*k ≤ d ∧ d ≤ 12*k ∧ d₀ ≤ d := by
      unfold k D at *
      omega
    let _ : NeZero k := ⟨hk.2.1.ne'⟩
    have hq : c * (d : ℝ)^2 ≤ ((M+N : ℕ) : ℝ) := by
      simpa only [Register.dim,Fintype.card_fin] using
        hfixed (.dim d) (by simpa [Register.dim] using hk.2.2.2.2) C (h.mono he)
    have hm := (law k hk.1).lower hk.2.2.1 hK hb hε.le h
    have hh : a ≤ min c (largeConstant c K b) := min_le_left _ _
    refine ⟨(mul_le_mul_of_nonneg_right (hh.trans (min_le_left _ _)) (by positivity)).trans hq,
      (mul_le_mul_of_nonneg_right (hh.trans (min_le_right _ _)) (by positivity)).trans ?_⟩
    exact padded_cubic hc hK hb hε.le (by omega) hk.2.2.2.1 hq hm

end QuantumSwitch.Accuracy.Lower.Frame
