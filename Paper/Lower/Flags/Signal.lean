import Paper.Lower.Flags.Ideal
import Paper.Lower.Flags.Norm
import Paper.Lower.Flags.Right
import Paper.Lower.Flags.Schedule
import Paper.Lower.Flags.Circuit

/-!
# Pointwise lower bound on a successful simulation with noisy inputs
-/

namespace QuantumSwitch.Paper.Lower.Flags

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Haar (bvalue)
open scoped ComplexConjugate

noncomputable section

open QuantumSwitch.Haar (StiefelArray gram0 gram1 order0 order1)
open scoped Matrix.Norms.L2Operator

variable {T : Register} [Nonempty T] {R : Type} [Fintype R]
  {M N : ℕ} {ε : ℝ}

private theorem noise_algebra {a b c d u : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : -u ≤ b) (hc : -u ≤ c) :
    a^2*d - (1-a^2)*u ≤ a*(a*d + (1-a)*b) + (1-a)*c := by
  have h := mul_le_mul_of_nonneg_left hb (mul_nonneg ha (sub_nonneg.mpr ha'))
  have k := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ha')
  linarith only [h,k]

theorem noisy {P Q A B D : Channel T T} {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : Mixture a P A D) (hq : Mixture a Q B D)
    (K : CMatrix (T × Fin 2 × T)) :
    a^2 * expect (qSwitch A B).map (probe T) K - (1-a^2) * ‖K‖ ≤
      expect (qSwitch P Q).map (probe T) K := by
  rw [expect_mixture (hp.switch Q),expect_mixture (switch_right hq A)]
  exact noise_algebra ha ha'
    (abs_le.mp (expect_norm (qSwitch A D) (probe_weight T) K)).1
    (abs_le.mp (expect_norm (qSwitch D Q) (probe_weight T) K)).1

theorem lower [DecidableEq R] [Nonempty R] (C : SwitchCircuit T M N)
    (hs : C.Simulates ε) (he : 0 ≤ ε)
    (W V : StiefelArray T R) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) :
    (1-η)^2 * (((gram0 W V * gram1 W V).trace).re / (Fintype.card R : ℝ)^2) -
      (1-(1-η)^2+2*ε) * ((‖order0 W V‖^2 + ‖order1 W V‖^2) / 2) ≤
      expect (C.output (mixed η h₀ h₁ W hw) (mixed η h₀ h₁ V hv)).map
        (probe T) (observable W V) := by
  have hp := mixture η h₀ h₁ W hw
  have hq := mixture η h₀ h₁ V hv
  have hn := noisy (sub_nonneg.mpr h₁) (sub_le_self _ h₀) hp hq (observable W V)
  rw [ideal W V hw hv] at hn
  have hc := (abs_le.mp (expect_difference (hs (mixed η h₀ h₁ W hw) (mixed η h₀ h₁ V hv))
    (probe_weight T) (observable W V))).1
  have hm : 0 ≤ 1-(1-η)^2+2*ε := by
    nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h₁),h₀,he]
  have hu := mul_le_mul_of_nonneg_left (observable_norm W V) hm
  linarith only [hn,hc,hu]

end

end QuantumSwitch.Paper.Lower.Flags
