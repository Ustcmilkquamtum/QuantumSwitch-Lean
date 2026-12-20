import Paper.Lower.Estimate.Plan
import Paper.Lower.Estimate.Energy

/-!
# The measured signal for one fixed replacement mask
-/

namespace QuantumSwitch.Paper.Lower.Estimate

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

variable {T : Register} {I R : Type} [Fintype I] [Fintype R] (W V : StiefelArray T R)

theorem residual0 (P : I → Coeffs T R) :
    weight (flatten (v0 P W V) - flatten (w0 P W V)) = D₀ W V P := by
  have he : flatten (v0 P W V) - flatten (w0 P W V) =
      flatten (fun o i j => Haar.factor T R * Haar.defect0 (P o) W V i j) := by
    funext p
    exact v0_sub P W V p.1 p.2.1 p.2.2
  rw [he,mass]
  rfl

theorem residual1 (P : I → Coeffs T R) :
    weight (flatten (v1 P W V) - flatten (w1 P W V)) = D₁ W V P := by
  have he : flatten (v1 P W V) - flatten (w1 P W V) =
      flatten (fun o i j => Haar.factor T R * Haar.defect1 (P o) W V i j) := by
    funext p
    exact v1_sub P W V p.1 p.2.1 p.2.2
  rw [he,mass]
  rfl

variable [Nonempty T] [Nonempty R] [DecidableEq R]
  {q n j : ℕ} (L : Plan T R q n) {τ a : ℝ}

namespace Plan

theorem pointwise (s : Mask n) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (hj : (j : ℝ) / Fintype.card R ≤ 1/2) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hwa : TailBound (block W) q j a) (hva : TailBound (block V) q j a) :
    L.signal s W V ≤ 35 * ((j : ℝ) / Fintype.card R + τ) *
      (orderMass W V + L.defect s W V) +
      τ⁻¹ * L.defect s W V + 2 * (8 * τ⁻¹ * L.reversal s W V) +
      2 * (8 * (1 + (q : ℝ) / Fintype.card R)^2 * (2 * (q : ℝ)^2 * a)) := by
  let P := L.model s 0
  let Q := L.model s 1
  have hf := fixed L.c L.ρ (L.A \ s) (L.B \ s) (all T n) (probe T) (probe T) 0 1 W V
    (L.disjoint_mask s) ((Finset.card_le_card Finset.sdiff_subset).trans L.a)
    ((Finset.card_le_card Finset.sdiff_subset).trans L.b)
    (probe_weight T) (probe_weight T) hw hv hj hτ ht hwa hva
  have hb : weight (flatten (v0 P W V)) + weight (flatten (v1 Q W V)) ≤ orderMass W V := by
    rw [mass,mass]
    exact add_le_add (v0_energy _ _ _ (L.bounded s 0 W V hw hv))
      (v1_energy _ _ _ (L.bounded s 1 W V hw hv))
  have he := replace_amplitudes _ _ (flatten (w0 P W V)) (flatten (w1 Q W V)) hτ
    (le_add_of_nonneg_left (by positivity : 0 ≤ (j : ℝ) / Fintype.card R))
    (b := 8 * τ⁻¹ * L.reversal s W V)
    (c := 8 * (1 + (q : ℝ) / Fintype.card R)^2 * (2 * (q : ℝ)^2 * a))
    (by rw [pair,mass,mass]; exact hf) hb
  rw [pair,residual0,residual1] at he
  exact he

end Plan

end

end QuantumSwitch.Paper.Lower.Estimate
