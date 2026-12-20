import Paper.Lower.Sharp.Signed

/-! # Exact test degrees of the other control in each mixed term -/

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
  {q n : ℕ} (L : Plan T R q n) (ι : T ↪ T × R) {C η : ℝ}

def mixedCharge (C : ℝ) (s : Mask n) (W V : StiefelArray T R) : ℝ :=
  let u := Estimate.flatten (v0 (L.model s 0) W V)
  let v := Estimate.flatten (v1 (L.model s 1) W V)
  let x := Estimate.flatten (w0 (L.model s 0) W V)
  let y := Estimate.flatten (w1 (L.model s 1) W V)
  let κ := rate (Fintype.card T) (Fintype.card R) q
  charge κ C y (u-x) + charge κ C x (v-y)

theorem mixed_control (H : Haar.OrbitBounds ι C) (hr : 2 ≤ Fintype.card R) (s : Mask n) :
    Controlled (fun X : Pairs (T × R) => mixedCharge L C s (cols ι X.1) (cols ι X.2)) := by
  simpa only [signedCharge,mixedCharge,Complex.ofReal_one,one_smul] using
    signed_control L ι 1 H hr s

theorem mean_control (H : Haar.OrbitBounds ι C) (hr : 2 ≤ Fintype.card R)
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) :
    Controlled (fun X : Pairs (T × R) =>
      avg η (fun s => mixedCharge L C s (cols ι X.1) (cols ι X.2))) := by
  simpa only [signedCharge,mixedCharge,Complex.ofReal_one,one_smul] using
    signed_mean_control L ι 1 H hr h₀ h₁

end

end QuantumSwitch.Paper.Lower.Sharp
