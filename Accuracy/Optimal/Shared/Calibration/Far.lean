import Accuracy.Optimal.Shared.Calibration.Near

/-! # Paying a Hilbert--Schmidt error for an exponentially small failure rate -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n m : ℕ} [NeZero k] {b : ℝ} {Ω : Set (Orient (Pair k) n)}
  {f : Orient (Pair k) n → CMatrix (Pair k)}

theorem far_bound (hm : 0 < m) (hΩ : MeasurableSet Ω)
    (hw : (draws (Pair k) n).real Ωᶜ ≤ Real.exp (-1024*k))
    (hf : Continuous f) (hc : Control Ω f b) (hb : 0 < b)
    (hu : ∀ p, ‖f p‖ ≤ k^2*b) :
    (draws (Pair k) n).real {p | p ∈ Ω ∧ ¬ Parts (centerAt f p)
      (16*notice k n b) (b*(spread n * m))} ≤ 2 * Real.exp (-(m:ℝ)*k^2) := by
  let μ := draws (Pair k) n
  let A := passing Ω f b
  let D := {p | ∀ q ∈ A, spread n * m ≤ gap p q}
  have hd : MeasurableSet D := by
    apply IsClosed.measurableSet
    unfold D
    simp only [Set.ofPred_forall]
    repeat' (apply isClosed_iInter; intro)
    rename_i q hq
    have he : Continuous (fun p => gap p q) := by unfold gap; fun_prop
    exact isClosed_le continuous_const he
  have hh : μ.real D * μ.real A ≤ Real.exp (-(m:ℝ)*k^2) := by
    have hk := NeZero.pos k
    have hs : Real.sqrt (((m*k^2:ℕ):ℝ) / Fintype.card (Pair k)) ≤ m := by
      simp only [Pair,Fintype.card_prod,Fintype.card_fin]
      push_cast
      rw [← sq,mul_div_cancel_right₀ _ (by positivity)]
      exact Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (by exact_mod_cast hm) (by decide)⟩
    refine (separated_rate (by positivity : 0 < m*k^2) hd (measurable_passing hΩ hf)
      (fun p hp q hq => (mul_le_mul_of_nonneg_left hs (spread_pos n).le).trans
        (hp q hq))).trans_eq ?_
    push_cast
    rw [neg_mul]
  have hh' : μ.real D ≤ 2 * Real.exp (-(m:ℝ)*k^2) := by
    have hs : 1/2 ≤ μ.real A := probable_pass hΩ hw hf hc hb hu
    nlinarith [mul_le_mul_of_nonneg_left hs (measureReal_nonneg (μ:=μ) (s:=D))]
  refine (measureReal_mono ?_).trans hh'
  rintro p ⟨hp,hn⟩ q ⟨hq,h₁⟩
  by_contra! h
  apply hn
  refine ⟨centerAt f q,f p-f q,?_,h₁,?_⟩
  · unfold centerAt
    abel
  exact (hc.lip p hp q hq).trans (mul_le_mul_of_nonneg_left h.le hb.le)

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
