import Paper.Lower.Sharp.Orientation
import Paper.Lower.Sharp.Signal

/-! # A two-sided finite estimate for Eq. (quad-mean) -/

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

private theorem signed_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U D V W Z : Ω → ℝ}
    (hU : Integrable U μ) (hD : Integrable D μ) (hV : Integrable V μ)
    (hW : Integrable W μ) (hZ : Integrable Z μ)
    {σ κ C g r : ℝ} (hk : 0 ≤ κ)
    (hv : (∫ x, V x ∂μ) ≤ 2*g) (hw : (∫ x, W x ∂μ) ≤ 2*r)
    (hz : (∫ x, Z x ∂μ) ≤ 0)
    (h : ∀ x, σ*(U x - D x) ≤ 2*κ*(V x + W x) + W x + 2*κ*C + Z x) :
    σ*((∫ x, U x ∂μ) - ∫ x, D x ∂μ) ≤ 4*κ*(g+r) + 2*r + 2*κ*C := by
  have h₀ : Integrable (fun x => 2*κ*(V x + W x)) μ := (hV.add hW).const_mul _
  have h₁ : Integrable (fun x => 2*κ*(V x + W x) + W x) μ := h₀.add hW
  have h₂ : Integrable (fun x => 2*κ*(V x + W x) + W x + 2*κ*C) μ :=
    h₁.add (integrable_const _)
  have hm := integral_mono ((hU.sub hD).const_mul σ) (h₂.add hZ) h
  simp only [Pi.sub_apply,Pi.add_apply] at hm
  rw [integral_const_mul,integral_sub hU hD,integral_add h₂ hZ,integral_add h₁ (integrable_const _),
    integral_add h₀ hW,integral_const_mul,integral_add hV hW,
    integral_const,probReal_univ,one_smul] at hm
  linarith only [hm,mul_le_mul_of_nonneg_left (add_le_add hv hw) hk,hw,hz]

def meanCost (G C : ℝ) (d r q : ℕ) : ℝ :=
  4 * rate d r q * (gramCost G d r + defectCost C d r q) +
    2 * defectCost C d r q + 2 * rate d r q * C

variable {T : Register} [Nonempty T] {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {q n : ℕ} (L : Plan T R q n) (ι : T ↪ T × R) {η σ G C : ℝ}

def openedSignal (η : ℝ) (X : Pairs (T × R)) : ℝ :=
  avg η (fun s => differentiated L s (cols ι X.1) (cols ι X.2))

def meanOpen (η : ℝ) : ℝ := ∫ X, openedSignal L ι η X ∂law (T × R)

omit [Nonempty R] [DecidableEq R] in
theorem differentiated_continuous (s : Mask n) :
    Continuous (fun Z : Haar.Inputs T R => differentiated L s Z.1 Z.2) := by
  unfold differentiated
  refine continuous_const.mul (Complex.continuous_re.comp ?_)
  refine continuous_finsetSum _ fun o _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => Continuous.mul (Complex.continuous_conj.comp ?_) ?_
  · unfold w1
    exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => Haar.bvalue_continuous _)
  · unfold w0
    exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => Haar.bvalue_continuous _)

theorem opened_integrable (η : ℝ) :
    Integrable (openedSignal L ι η) (law (T × R)) :=
  integrable_finsetSum Finset.univ fun s _ =>
    (Haar.columns_integrable ι (differentiated L s)
      (differentiated_continuous L s)).const_mul (prob η s)

theorem signed_interference (H : Haar.OrbitBounds ι C) (hr : 2 ≤ Fintype.card R)
    (HG : Gaussian.meanOrder ι ≤ gramCost G (Fintype.card T) (Fintype.card R))
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hσ : |σ| = 1) :
    σ * (meanSignal L ι η - meanOpen L ι η) ≤
      meanCost G C (Fintype.card T) (Fintype.card R) q := by
  have hv := (mean_order ι).le.trans (mul_le_mul_of_nonneg_left HG (by norm_num : (0:ℝ) ≤ 2))
  have hw := L.mean_residual ι h₀ h₁ H hr
  have hz := signed_mean_control L ι σ H hr h₀ h₁
  refine signed_integral (measured_integrable L ι η) (opened_integrable L ι η) (order_integrable ι)
    (L.residual_integrable ι η) (Haar.pair_integrable hz.regular)
    (rate_nonneg _ _ _) hv hw hz.bound ?_
  intro X
  exact difference_avg L _ _ C (Haar.cols_iso ι X.1) (Haar.cols_iso ι X.2) h₀ h₁ hσ

/-- The average of the signed interference differences is controlled in
absolute value. All calls sharing an isometry use a single Haar variable. -/
theorem quad_mean (H : Haar.OrbitBounds ι C) (hr : 2 ≤ Fintype.card R)
    (HG : Gaussian.meanOrder ι ≤ gramCost G (Fintype.card T) (Fintype.card R))
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) :
    |meanSignal L ι η - meanOpen L ι η| ≤
      meanCost G C (Fintype.card T) (Fintype.card R) q := by
  have hp := signed_interference L ι H hr HG h₀ h₁ (abs_one : |(1:ℝ)| = 1)
  have hn := signed_interference L ι H hr HG h₀ h₁ (by norm_num : |(-1:ℝ)| = 1)
  exact abs_le.mpr ⟨by linarith only [hn],by linarith only [hp]⟩

end

end QuantumSwitch.Paper.Lower.Sharp
