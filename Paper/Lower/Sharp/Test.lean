import Paper.Lower.Sharp.Energy
import Paper.Lower.Sharp.Mixed
import Paper.Lower.Estimate.Experiment

/-!
# Common-pair test with the mixed terms retained

The residual squared norms occur with coefficient one even when the
parameter in Young's inequality for the two temporal orders tends to zero.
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

variable {T : Register} [Nonempty T] {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {q n j : ℕ} (L : Plan T R q n) (W V : StiefelArray T R) {a τ η ε Ctail : ℝ}

theorem pattern_bound (C : ℝ) (s : Mask n) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (hj : (j : ℝ) / Fintype.card R ≤ 1/2) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hwa : TailBound (block W) q j a) (hva : TailBound (block V) q j a) :
    let κ := rate (Fintype.card T) (Fintype.card R) q
    L.signal s W V ≤ 35 * ((j : ℝ) / Fintype.card R + τ + κ) *
      (orderMass W V + L.defect s W V) + L.defect s W V + 2 * (8 * τ⁻¹ * L.reversal s W V) +
      2 * (8 * (1 + (q : ℝ) / Fintype.card R)^2 * (2 * (q : ℝ)^2 * a)) +
      2 * κ * C + mixedCharge L C s W V := by
  intro κ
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
  have he := pair_energy _ _ (Estimate.flatten (w0 P W V)) (Estimate.flatten (w1 Q W V)) C
    (show 0 ≤ (j:ℝ) / Fintype.card R + τ by positivity) (rate_nonneg (Fintype.card T) (Fintype.card R) q)
    (b := 8 * τ⁻¹ * L.reversal s W V)
    (c := 8 * (1 + (q : ℝ) / Fintype.card R)^2 * (2 * (q : ℝ)^2 * a))
    (by rw [Estimate.pair,Estimate.mass,Estimate.mass]; exact hf) hb
  rw [Estimate.pair,residual0,residual1] at he
  exact he

theorem averaged_bound (C : ℝ)
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (h : Admissible ε η τ Ctail (Fintype.card T) (Fintype.card R) q j)
    (hwa : TailBound (block W) q j a) (hva : TailBound (block V) q j a) :
    let κ := rate (Fintype.card T) (Fintype.card R) q
    avg η (fun s => L.signal s W V) ≤
      35 * ((j : ℝ) / Fintype.card R + τ + κ) * (orderMass W V + L.residual η W V) +
      L.residual η W V + (32 * τ⁻¹ * reverseCost η (Fintype.card T) q + 2*κ*C) +
      32 * (1 + (q : ℝ) / Fintype.card R)^2 * (q : ℝ)^2 * a +
      avg η (fun s => mixedCharge L C s W V) := by
  intro κ
  have he := avg_mono h.noise_pos.le h.noise_le (fun s =>
    pattern_bound L W V C s hw hv h.ratio h.tau_pos h.tau_le hwa hva)
  rw [avg_add,avg_add,avg_add,avg_add,avg_add,avg_mul,avg_add,avg_const,
    avg_mul,avg_mul,avg_const,avg_const] at he
  refine he.trans ?_
  have hr := mul_le_mul_of_nonneg_left (L.avg_reversal W V h.budget hw hv
    h.noise_pos h.noise_le) (show 0 ≤ τ⁻¹ from (inv_pos.mpr h.tau_pos).le)
  unfold Plan.residual
  linarith only [hr]

end

end QuantumSwitch.Paper.Lower.Sharp
