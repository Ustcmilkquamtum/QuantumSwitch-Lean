import Paper.Lower.Sharp.Signal

/-! # Integrating the bound while keeping orthogonality of the mixed products -/

namespace QuantumSwitch.Paper.Lower.Sharp

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Estimate
noncomputable section

private theorem mean_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V W Y Z : Ω → ℝ} (hU : Integrable U μ) (hV : Integrable V μ)
    (hW : Integrable W μ) (hY : Integrable Y μ) (hZ : Integrable Z μ)
    {a b c g r t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hv : (∫ x, V x ∂μ) ≤ 2*g) (hw : (∫ x, W x ∂μ) ≤ 2*r)
    (hy : (∫ x, Y x ∂μ) ≤ t) (hz : (∫ x, Z x ∂μ) ≤ 0)
    (h : ∀ x, U x ≤ 35*a*(V x + W x) + W x + b + c*Y x + Z x) :
    (∫ x, U x ∂μ) ≤ 70*a*(g+r) + 2*r + b + c*t := by
  have h₀ : Integrable (fun x => 35*a*(V x + W x)) μ := (hV.add hW).const_mul _
  have h₁ : Integrable (fun x => 35*a*(V x + W x) + W x) μ := h₀.add hW
  have h₂ : Integrable (fun x => 35*a*(V x + W x) + W x + b) μ := h₁.add (integrable_const b)
  have h₃ : Integrable (fun x => 35*a*(V x + W x) + W x + b + c*Y x) μ :=
    h₂.add (hY.const_mul _)
  have hm := integral_mono hU (h₃.add hZ) h
  refine hm.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h₃ hZ,integral_add h₂ (hY.const_mul _),integral_add h₁ (integrable_const b),
    integral_add h₀ hW,integral_const_mul,integral_add hV hW,integral_const_mul,
    integral_const,probReal_univ,one_smul]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hv hw) ha,hw,
    mul_le_mul_of_nonneg_left hy hc,hz]

variable {T : Register} [Nonempty T] {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {q n j : ℕ} (L : Plan T R q n) (ι : T ↪ T × R) {ε η τ G C O : ℝ}

theorem signal_upper
    (h : Admissible ε η τ C (Fintype.card T) (Fintype.card R) q j)
    (H : Haar.OrbitBounds ι O)
    (HG : Gaussian.meanOrder ι ≤ gramCost G (Fintype.card T) (Fintype.card R))
    (Hm : MeasurableSet (bad ι C))
    (Hbad : unitaryHaarMeasure.real (bad ι C) ≤ C * Real.exp (-(Fintype.card T:ℝ))) :
    meanSignal L ι η ≤ upper η τ G C O (Fintype.card T) (Fintype.card R) q j := by
  have hv := (mean_order ι).le.trans (mul_le_mul_of_nonneg_left HG (by norm_num : (0:ℝ) ≤ 2))
  have hw := L.mean_residual ι h.noise_pos.le h.noise_le H h.rank
  have hz := mean_control L ι H h.rank h.noise_pos.le h.noise_le
  have hy : (∫ X, penalty (bad ι C) j X ∂law (T × R)) ≤ tailCost C (Fintype.card T) j := by
    rw [mean_penalty _ _ Hm,tailCost,mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left Hbad (by norm_num))
  have ha := add_nonneg (add_nonneg (by positivity : 0 ≤ (j:ℝ) / Fintype.card R)
    h.tau_pos.le) (rate_nonneg (Fintype.card T) (Fintype.card R) q)
  have hc : 0 ≤ 32*(1+(q:ℝ)/Fintype.card R)^2*(q:ℝ)^2 := by positivity
  unfold meanSignal upper
  refine mean_bound (measured_integrable L ι η) (order_integrable ι) (L.residual_integrable ι η)
    (penalty_integrable _ _ Hm) (Haar.pair_integrable hz.regular) ha hc hv hw hy hz.bound ?_
  intro X
  have ht := pair_tail ι C h.width X
  exact averaged_bound L _ _ O (Haar.cols_iso ι X.1) (Haar.cols_iso ι X.2) h ht.1 ht.2

end

end QuantumSwitch.Paper.Lower.Sharp
