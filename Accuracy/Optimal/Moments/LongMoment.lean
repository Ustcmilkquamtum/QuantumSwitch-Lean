import Accuracy.Optimal.Moments.PowerCost
import Accuracy.Optimal.Moments.OutcomeIntegral

/-! # The high moment and the outcome-dependent column in Draft 3 -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

set_option maxHeartbeats 850000

/-- Lemma S5.12. The vector is the full state at the end of any given prefix.
The phase, both orientations, basis of output directions and the instrument
selected on the complementary registers are universally quantified. -/
theorem long_moment (A : ℝ) (ha : 1 ≤ A) :
    ∃ δ C B : ℝ, 0 < δ ∧ 0 < C ∧ 0 < B ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → 1 ≤ load q k → ∀ r : ℝ,
      0 ≤ r → r ≤ 1/Real.sqrt (k*load q k) →
      ∀ P : Chain k q, weight P.start ≤ 1 → P.Controlled A →
      ∀ D : P.Split, (∀ s, (D.slot s).Local A r) → ∀ c e : Bit, c ≠ e →
      (∀ u : Axes k, ∀ ω : ℂ, ‖ω‖ = 1 → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ δ*k →
        Real.sqrt (waveCost u c e (ω/(q:ℂ)) m P.run) ≤ C^m ∧
        Real.sqrt (sizeField ((wave u c e)^[m] P.run)) ≤ (C*q)^m) ∧
      (Real.log (2*k)^2 ≤ load q k → ∀ (Ω : Type) [MeasurableSpace Ω]
        (μ : Measure Ω) (Y : Ω → Register) (K : (z : Ω) → Matrix (Y z) P.Last ℂ),
        Integrable (fun z => (K z)ᴴ * K z) μ → (∫ z, (K z)ᴴ * K z ∂μ) ≤ 1 →
        ∀ v : Ω → Fin k → ℂ, (∀ z, weight (v z) = 1) →
        ∀ U : CMatrix (Fin k), Uᴴ * U = 1 →
          (∀ i, AEStronglyMeasurable (fun z => v z i) μ) →
          Integrable (fun z => P.reading c e (K z) (v z) U) μ ∧
          (∫ z, P.reading c e (K z) (v z) U ∂μ) ≤ B*(q:ℝ)^2) := by
  obtain ⟨B,hb,k₀,hr⟩ := log_prefix_estimate A ha
  have hw := zero_lt_one.trans_le (window_ge ha)
  have hf := zero_lt_one.trans_le (factor_ge ha)
  have hs := rescalePair_pos ha
  have hh := zero_lt_one.trans_le (headroom_ge ha)
  have ha' := zero_lt_one.trans_le ha
  refine ⟨(window A)⁻¹,max (rescalePair A * factor A) (16*A*headroom A),B,
    by positivity,by positivity,hb,k₀,?_⟩
  intro k q hk hk₀ hl r hn hsmall P hp hc D hD c e he
  have h : Chain.DataBounds D A r := ⟨ha,hl,hn,hsmall,hp,hc,hD⟩
  constructor
  · intro u ω ho m hm hm'
    have hw' := (le_inv_mul_iff₀ hw).mp hm'
    exact ⟨(h.hermitian_moment u hm hw' he ho).trans
      (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _),
      (h.oriented_moment u hm hw' he).trans
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg q)) _)⟩
  intro hlog Ω inst μ Y K hi ht v hv U hu hm
  obtain ⟨L,a,ξ,hh,_⟩ := h.front_all (Fin.last q)
  have hh' : Tracks (X := P.Last) (n := q) a P.run ξ := hh
  exact Chain.general_reading h he (by positivity : 0 ≤ B*(q:ℝ)^2)
    (fun Z => hr hk₀ hlog r hn hsmall P hp hc D hD Z c e he) K hi ht v hv hu
      (Chain.reading_measurable hh' c e K hi hm hu)

end QuantumSwitch.Accuracy.Optimal.Moments
