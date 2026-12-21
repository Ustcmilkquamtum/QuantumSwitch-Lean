import Accuracy.Optimal.Moments.Chosen
import Accuracy.Optimal.Shared.TapeCut

/-! # The derivative estimate for the entire physical prefix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024


/-- Haar-averaged charge for the directed transfers, with arbitrary
finite memory outcomes chosen before selecting a source direction. -/
theorem column_range :
  ∀ A : ℝ, 1 ≤ A → ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → SufficientLoad k q →
      ∀ (z : ℝ), 0 ≤ z → z ≤ 1/Real.sqrt (k*load q k) →
      ∀ (P : Chain k q), weight P.start ≤ 1 → P.Controlled A →
      ∀ (D : P.Split), (∀ s, (D.slot s).Local A z) →
      ∀ (K : P.Choice) (c e : Bit), c ≠ e →
        K.wordCost c e ≤ B * (q : ℝ)^2 := by
  intro A ha
  obtain ⟨B,hb,k₀,hcut⟩ := tape_cut A ha
  refine ⟨allCost A B,allCost_pos ha hb.le,max k₀ (4*mesh A),?_⟩
  intro k q hk hk₀ hL z hz hz' P hw hc D hd K c e hne
  have hf := hL.1
  have h : Chain.DataBounds D A z := ⟨ha,hf,hz,hz',hw,hc,hd⟩
  obtain ⟨R,hR,hR',hi,hu⟩ := hcut (k := k) (q := q) (by omega) hf P hc
  obtain ⟨m,ho⟩ := choose_order ha (show 4*mesh A ≤ k by omega)
  obtain ⟨L,a,ξ,ht,hr⟩ := h.front_all (Fin.last q)
  have ht' : Tracks (n := q) (X := P.Last) a P.run ξ := ht
  have he : weight (leftover (X := P.Last) (q := q) R ξ) ≤ Real.exp (-(k*load q k)) :=
    (ht'.records (1-R)).size.ge.trans (mean_weight_le _ hu)
  exact (K.word_le ht' hne).trans (h.paid_integral K hi hb.le hR hR' hL ho hne ht' hr he)

/-- The application to the large-budget experiment. -/
theorem prefix_estimate : PrefixEstimate := by
  intro A ha
  obtain ⟨B,hB,k₀,h⟩ := column_range A ha
  exact ⟨B,hB,k₀,fun {_ _} _ hk hL => h hk (sufficient_sqrt hL)⟩

/-- The full logarithmic range of the column bound in Lemma S5.12. -/
theorem log_prefix_estimate :
  ∀ A : ℝ, 1 ≤ A → ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → Real.log (2*k)^2 ≤ load q k →
      ∀ (z : ℝ), 0 ≤ z → z ≤ 1/Real.sqrt (k*load q k) →
      ∀ (P : Chain k q), weight P.start ≤ 1 → P.Controlled A →
      ∀ (D : P.Split), (∀ s, (D.slot s).Local A z) →
      ∀ (K : P.Choice) (c e : Bit), c ≠ e →
        K.wordCost c e ≤ B * (q : ℝ)^2 := by
  intro A ha
  obtain ⟨B,hB,k₀,h⟩ := column_range A ha
  refine ⟨B,hB,max k₀ ⌈Real.exp 1⌉₊,?_⟩
  intro k q hk hk₀ hL
  exact h ((le_max_left _ _).trans hk₀)
    (sufficient_log ((le_max_right _ _).trans hk₀) hL)

end QuantumSwitch.Accuracy.Optimal.Moments
