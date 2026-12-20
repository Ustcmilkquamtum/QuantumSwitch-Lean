import Paper.Lower.Estimate.Residual
import Paper.Lower.Estimate.Orders
import Paper.Lower.Estimate.Integration
import Paper.Lower.Estimate.Experiment

/-!
# Finite-dimensional obstruction for any adaptive switch simulator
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

variable {T : Register} [Nonempty T] {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {q j M N : ℕ} {ε η τ Cgram Ctail Corbit : ℝ}

/-- Separate the spectral, exceptional-set and orbit inputs from the
scalar inequality. No asymptotic assumptions occur here. -/
theorem scalar (C : SwitchCircuit T M N) (hs : C.Simulates ε) (hq : M + N ≤ q)
    (ι : T ↪ T × R) (ρ : R ↪ T × T)
    (h : Admissible ε η τ Ctail (Fintype.card T) (Fintype.card R) q j)
    (H : Haar.OrbitBounds ι Corbit)
    (HG : Gaussian.meanOrder ι ≤ gramCost Cgram (Fintype.card T) (Fintype.card R))
    (Hm : MeasurableSet (bad ι Ctail))
    (Hbad : unitaryHaarMeasure.real (bad ι Ctail) ≤
      Ctail * Real.exp (-(Fintype.card T:ℝ))) :
    Formula ε η τ Cgram Ctail Corbit (Fintype.card T) (Fintype.card R) q j := by
  obtain ⟨L,hC⟩ := Plan.exists_plan C ρ hq
  have hi := mean_inequality (cross_integrable ι) (order_integrable ι)
    (L.residual_integrable ι η) (penalty_integrable (bad ι Ctail) j Hm)
    ((1-η)^2) (1-(1-η)^2+2*ε) (35*((j:ℝ)/Fintype.card R+τ)) τ⁻¹
    (32*τ⁻¹*reverseCost η (Fintype.card T) q)
    (32*(1+(q:ℝ)/Fintype.card R)^2*(q:ℝ)^2) (L.trial C ι hC hs h)
  have hv := (mean_order ι).le.trans (mul_le_mul_of_nonneg_left HG (by norm_num : (0:ℝ) ≤ 2))
  have hw := L.mean_residual ι h.noise_pos.le h.noise_le H h.rank
  have hy : (∫ X, penalty (bad ι Ctail) j X ∂law (T × R)) ≤
      tailCost Ctail (Fintype.card T) j := by
    rw [mean_penalty _ _ Hm,tailCost,mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left Hbad (by norm_num))
  have hx := add_nonneg (by positivity : 0 ≤ (j:ℝ)/Fintype.card R) h.tau_pos.le
  have hz : 0 ≤ 32*(1+(q:ℝ)/Fintype.card R)^2*(q:ℝ)^2 := by positivity
  exact collect h.epsilon h.noise_pos h.noise_le h.tau_pos hx hz (mean_cross ι h.rank)
    hv hw hy hi

end

end QuantumSwitch.Paper.Lower.Estimate
