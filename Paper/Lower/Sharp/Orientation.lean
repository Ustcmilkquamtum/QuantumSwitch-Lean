import Paper.Lower.Sharp.Signed
import Paper.Lower.Sharp.Energy

/-! # Signed differences between measured and differentiated interference -/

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

variable {X : Type} [Fintype X] {σ η : ℝ}

private theorem scaled_charge (x y : X → ℂ) (κ C : ℝ) (hσ : |σ| = 1) :
    charge κ C ((σ : ℂ) • x) y =
      σ*(2*(overlap x y).re) - κ*(weight x+C) := by
  have hw : weight ((σ : ℂ) • x) = weight x := by
    simp only [weight,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      hσ,one_mul]
  have hs : overlap ((σ : ℂ) • x) y = (σ : ℂ) * overlap x y := by
    simp only [overlap,Pi.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal,mul_assoc,
      Finset.mul_sum]
  rw [charge,hw,hs,Complex.re_ofReal_mul]
  ring

theorem difference_energy (u v x y : X → ℂ) (C : ℝ) {d κ : ℝ}
    (hσ : |σ| = 1) (hk : 0 ≤ κ) (hd : weight u + weight v ≤ d) :
    σ * (2 * (overlap v u).re - 2 * (overlap y x).re) ≤
      2 * κ * (d + (weight (u-x) + weight (v-y))) +
      (weight (u-x) + weight (v-y)) + 2*κ*C +
      (charge κ C ((σ : ℂ) • y) (u-x) + charge κ C ((σ : ℂ) • x) (v-y)) := by
  have hs : weight x + weight y ≤ 2 * (d + (weight (u-x) + weight (v-y))) := by
    linarith only [hd,opened_weight u x,opened_weight v y]
  have hh : (overlap v u).re =
      (overlap y x).re + (overlap (v-y) (u-x)).re +
      (overlap y (u-x)).re + (overlap x (v-y)).re := by
    rw [overlap_flip (v-y) x,Complex.conj_re]
    simp only [overlap_sub_left,overlap_sub_right,Complex.sub_re]
    ring
  have hh' := congrArg (σ * ·) hh
  have hz (z : ℂ) : σ * z.re ≤ ‖z‖ := by
    apply (le_abs_self _).trans
    rw [abs_mul,hσ,one_mul]
    exact z.abs_re_le_norm
  have hw := (hz _).trans (Coherent.young (v-y) (u-x) zero_lt_one)
  rw [inv_one] at hw
  rw [scaled_charge _ _ _ _ hσ,scaled_charge _ _ _ _ hσ]
  linarith only [hh',hw,mul_le_mul_of_nonneg_left hs hk]

variable {T : Register} [Nonempty T] {R : Type} [Fintype R] [DecidableEq R]
  {q n : ℕ} (L : Plan T R q n) (W V : StiefelArray T R)

def differentiated (s : Mask n) (W V : StiefelArray T R) : ℝ :=
  2 * (∑ o, ∑ i, ∑ j, conj (w1 (L.model s 1) W V o i j) *
    w0 (L.model s 0) W V o i j).re

theorem difference_at (C : ℝ) (s : Mask n) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (hσ : |σ| = 1) :
    let κ := rate (Fintype.card T) (Fintype.card R) q
    σ * (L.signal s W V - differentiated L s W V) ≤
      2 * κ * (orderMass W V + L.defect s W V) +
      L.defect s W V + 2*κ*C + signedCharge L σ C s W V := by
  intro κ
  let P := L.model s 0
  let Q := L.model s 1
  have hb : weight (Estimate.flatten (v0 P W V)) + weight (Estimate.flatten (v1 Q W V))
      ≤ orderMass W V := by
    rw [Estimate.mass,Estimate.mass]
    exact add_le_add (v0_energy _ _ _ (L.bounded s 0 W V hw hv))
      (v1_energy _ _ _ (L.bounded s 1 W V hw hv))
  have he := difference_energy _ _ (Estimate.flatten (w0 P W V)) (Estimate.flatten (w1 Q W V)) C
    hσ (rate_nonneg (Fintype.card T) (Fintype.card R) q) hb
  rw [Estimate.pair,Estimate.pair,residual0,residual1] at he
  exact he

theorem difference_avg (C : ℝ) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hσ : |σ| = 1) :
    let κ := rate (Fintype.card T) (Fintype.card R) q
    σ * (avg η (fun s => L.signal s W V) - avg η (fun s => differentiated L s W V)) ≤
      2 * κ * (orderMass W V + L.residual η W V) +
      L.residual η W V + 2*κ*C + avg η (fun s => signedCharge L σ C s W V) := by
  intro κ
  have he := avg_mono h₀ h₁ (fun s => difference_at L W V C s hw hv hσ)
  rw [avg_mul,avg_add,avg_add,avg_add,avg_mul,avg_add,avg_const,avg_const] at he
  simpa only [Plan.residual,avg,mul_sub,Finset.sum_sub_distrib] using he

end

end QuantumSwitch.Paper.Lower.Sharp
