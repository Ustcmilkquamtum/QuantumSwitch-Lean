import Paper.Lower.Sharp.Interference
import Paper.Lower.Sharp.Mean

/-!
# Both temporal orders after the derivative substitutions

A free positive Young parameter controls the equal-pair term. The
different-pair term uses the coherent insertion estimate before any
absolute values are taken over the vacancy labels.
-/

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

def temporalCost (η τ G C O : ℝ) (d r q j : ℕ) : ℝ :=
  64 * ((j:ℝ)/r + τ) * (gramCost G d r + defectCost O d r q) +
    32 * τ⁻¹ * reverseCost η d q +
    32 * (1+(q:ℝ)/r)^2 * (q:ℝ)^2 * tailCost C d j

variable {T : Register} [Nonempty T] {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {q n j : ℕ} (L : Plan T R q n) (W V : StiefelArray T R) {a τ η ε G C O : ℝ}

theorem temporal_at (s : Mask n) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (hj : (j : ℝ) / Fintype.card R ≤ 1/2) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hwa : TailBound (block W) q j a) (hva : TailBound (block V) q j a) :
    |differentiated L s W V| ≤
      32*((j : ℝ)/Fintype.card R+τ)*(orderMass W V + L.defect s W V) +
      16*τ⁻¹*L.reversal s W V + 32*(1+(q:ℝ)/Fintype.card R)^2*(q:ℝ)^2*a := by
  let P := L.model s 0
  let Q := L.model s 1
  have hf := fixed L.c L.ρ (L.A \ s) (L.B \ s) (all T n) (probe T) (probe T) 0 1 W V
    (L.disjoint_mask s) ((Finset.card_le_card Finset.sdiff_subset).trans L.a)
    ((Finset.card_le_card Finset.sdiff_subset).trans L.b)
    (probe_weight T) (probe_weight T) hw hv hj hτ ht hwa hva
  have hb : weight (Estimate.flatten (v0 P W V)) + weight (Estimate.flatten (v1 Q W V))
      ≤ orderMass W V := by
    rw [Estimate.mass,Estimate.mass]
    exact add_le_add (v0_energy _ _ _ (L.bounded s 0 W V hw hv))
      (v1_energy _ _ _ (L.bounded s 1 W V hw hv))
  have hx := opened_weight (Estimate.flatten (v0 P W V)) (Estimate.flatten (w0 P W V))
  have hy := opened_weight (Estimate.flatten (v1 Q W V)) (Estimate.flatten (w1 Q W V))
  rw [Estimate.mass,residual0] at hx
  rw [Estimate.mass,residual1] at hy
  have hxy : (∑ o, ∑ i, ∑ j, ‖w0 P W V o i j‖^2) + (∑ o, ∑ i, ∑ j, ‖w1 Q W V o i j‖^2)
      ≤ 2 * (orderMass W V + L.defect s W V) := by
    change _ ≤ 2 * (orderMass W V + (D₀ W V P + D₁ W V Q))
    linarith only [hx,hy,hb]
  rw [differentiated,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hf)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have he := mul_le_mul_of_nonneg_left hxy (show 0 ≤ (j:ℝ)/Fintype.card R+τ by positivity)
  dsimp only [Plan.reversal,Plan.model,P,Q] at he ⊢
  linarith only [he]

private theorem abs_avg {m : ℕ} {f : Mask m → ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) :
    |avg η f| ≤ avg η (fun s => |f s|) := by
  unfold avg
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun s _ => by rw [abs_mul,abs_of_nonneg (prob_nonneg h₀ h₁ s)]

theorem temporal_avg (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (h : Admissible ε η τ C (Fintype.card T) (Fintype.card R) q j)
    (hwa : TailBound (block W) q j a) (hva : TailBound (block V) q j a) :
    |avg η (fun s => differentiated L s W V)| ≤
      32*((j : ℝ)/Fintype.card R+τ)*(orderMass W V + L.residual η W V) +
      32*τ⁻¹*reverseCost η (Fintype.card T) q + 32*(1+(q:ℝ)/Fintype.card R)^2*(q:ℝ)^2*a := by
  apply (abs_avg h.noise_pos.le h.noise_le).trans
  have he := avg_mono h.noise_pos.le h.noise_le (fun s =>
    temporal_at L W V s hw hv h.ratio h.tau_pos h.tau_le hwa hva)
  rw [avg_add,avg_add,avg_mul,avg_add,avg_const,avg_mul,avg_const] at he
  refine he.trans ?_
  have hr := mul_le_mul_of_nonneg_left (L.avg_reversal W V h.budget hw hv
    h.noise_pos h.noise_le) (show 0 ≤ τ⁻¹ from (inv_pos.mpr h.tau_pos).le)
  unfold Plan.residual
  linarith only [hr]

private theorem integral_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V W Y : Ω → ℝ} (hU : Integrable U μ)
    (hV : Integrable V μ) (hW : Integrable W μ) (hY : Integrable Y μ)
    {a b c g r t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hv : (∫ x, V x ∂μ) ≤ 2*g) (hw : (∫ x, W x ∂μ) ≤ 2*r)
    (hy : (∫ x, Y x ∂μ) ≤ t)
    (h : ∀ x, |U x| ≤ 32*a*(V x + W x) + b + c*Y x) :
    |∫ x, U x ∂μ| ≤ 64*a*(g+r) + b + c*t := by
  have h₀ : Integrable (fun x => 32*a*(V x + W x)) μ := (hV.add hW).const_mul _
  have h₁ : Integrable (fun x => 32*a*(V x + W x) + b) μ := h₀.add (integrable_const _)
  have hm := integral_mono hU.abs (h₁.add (hY.const_mul c)) h
  have hu : |∫ x, U x ∂μ| ≤ ∫ x, |U x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) U
  refine (hu.trans hm).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h₁ (hY.const_mul _),integral_add h₀ (integrable_const _),
    integral_const_mul,integral_const_mul,integral_add hV hW,integral_const,probReal_univ,one_smul]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hv hw) ha,mul_le_mul_of_nonneg_left hy hc]

theorem temporal_bound (ι : T ↪ T × R)
    (h : Admissible ε η τ C (Fintype.card T) (Fintype.card R) q j)
    (H : Haar.OrbitBounds ι O)
    (HG : Gaussian.meanOrder ι ≤ gramCost G (Fintype.card T) (Fintype.card R))
    (Hm : MeasurableSet (bad ι C))
    (Hbad : unitaryHaarMeasure.real (bad ι C) ≤ C * Real.exp (-(Fintype.card T:ℝ))) :
    |meanOpen L ι η| ≤ temporalCost η τ G C O (Fintype.card T) (Fintype.card R) q j := by
  have hv := (mean_order ι).le.trans (mul_le_mul_of_nonneg_left HG (by norm_num : (0:ℝ) ≤ 2))
  have hw := L.mean_residual ι h.noise_pos.le h.noise_le H h.rank
  have hy : (∫ X, penalty (bad ι C) j X ∂law (T × R)) ≤ tailCost C (Fintype.card T) j := by
    rw [mean_penalty _ _ Hm,tailCost,mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left Hbad (by norm_num))
  have ha := add_nonneg (by positivity : 0 ≤ (j:ℝ)/Fintype.card R) h.tau_pos.le
  have hc : 0 ≤ 32*(1+(q:ℝ)/Fintype.card R)^2*(q:ℝ)^2 := by positivity
  unfold meanOpen temporalCost
  refine integral_bound (opened_integrable L ι η) (order_integrable ι) (L.residual_integrable ι η)
    (penalty_integrable _ _ Hm) ha hc hv hw hy ?_
  intro X
  have ht := pair_tail ι C h.width X
  exact temporal_avg L _ _ (Haar.cols_iso ι X.1) (Haar.cols_iso ι X.2) h ht.1 ht.2

end

end QuantumSwitch.Paper.Lower.Sharp
