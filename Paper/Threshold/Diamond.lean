import Paper.Threshold.Result
import QuantumSwitch.Channels.Diamond

/-! # Exact worst-case diamond error of the dephasing circuit -/

open QIT Matrix
noncomputable section
namespace QuantumSwitch.Paper.Threshold

theorem unassisted_le {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] (P Q : Channel X Y) (ρ : State X) :
    (P.applyState ρ).normalizedTraceDistance (Q.applyState ρ) ≤ Channel.diamondTraceDistance P Q := by
  have h : CompleteBound P Q (Channel.diamondTraceDistance P Q) :=
    CompleteBound.iff_diamond.mpr le_rfl
  let σ := ρ.prod ρ
  have hs := h X σ
  let A := ((P.prod (Channel.idChannel X)).applyState σ).matrix
  let B := ((Q.prod (Channel.idChannel X)).applyState σ).matrix
  change 1/2 * traceNorm (A - B) ≤ _ at hs
  have he : partialTraceB (A-B) = (P.applyState ρ).matrix - (Q.applyState ρ).matrix := by
    have h₁ : partialTraceB A = (P.applyState ρ).matrix := Channel.partialTraceB_applyState_prod ..
    have h₂ : partialTraceB B = (Q.applyState ρ).matrix := Channel.partialTraceB_applyState_prod ..
    rw [← h₁,← h₂]
    ext i j
    simp [partialTraceB,Finset.sum_sub_distrib]
  change 1/2 * traceNorm ((P.applyState ρ).matrix - (Q.applyState ρ).matrix) ≤ _
  rw [← he]
  exact (mul_le_mul_of_nonneg_left (traceNorm_partialTraceB_le_matrix (A-B)) (by norm_num)).trans hs

theorem diamond_exact (T : Register) [Nonempty T] :
    let A := Channel.idChannel T
    Channel.diamondTraceDistance (SwitchCircuit.output (circuit T) A A) (qSwitch A A) = 1/2 := by
  let A := Channel.idChannel T
  let ρ := State.maximallyMixed T
  refine le_antisymm (CompleteBound.iff_diamond.mp (simulates T A A)) ?_
  exact (attained (H := T) ρ).symm.le.trans (unassisted_le ..)

end QuantumSwitch.Paper.Threshold
