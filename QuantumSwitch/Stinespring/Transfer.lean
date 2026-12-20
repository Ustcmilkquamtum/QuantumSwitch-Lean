import QuantumSwitch.Stinespring.JointTest
import QuantumSwitch.Channels.Compose
import QuantumSwitch.Stinespring.ABA

/-!
# Transferring the joint dilation error to a switch error

The preparation and final operation are independent of the channel inputs
and of the hidden draw. The middle operation uses one ordinary B slot.

Source: arXiv:2611.10615v5 S4, proof of Corollary S4.1, and Accuracy Note,
the argument for Eq. (5). This file handles the error transfer. The query
count is a separate statement about replacing a slot in a circuit.
-/

namespace QuantumSwitch

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ABA

variable {T E S : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  [Fintype S] [DecidableEq S]

variable (φ : PureVector T) (A B : Channel T T)

/-- Each draw gives the same switched output after the environment exchange
and discarding. This holds even when the input retains arbitrary coherence
with an external reference. -/
theorem postprocess_draw (v : Dilation A E) (ρ : State ((Fin 2 × T) × S)) :
    ((finish T E).prod (Channel.idChannel S)).applyState
      (DilationLaw.idealOutput (intervene E B)
        (((prepare φ).prod (Channel.idChannel S)).applyState ρ) v) =
      ((qSwitch A B).prod (Channel.idChannel S)).applyState ρ := by
  unfold DilationLaw.idealOutput
  rw [← Wires.prod_id_comp_applyState, ← Wires.prod_id_comp_applyState]
  rw [← circuit_exact_of_dilation φ v.iso B A v.realizes]
  rfl

variable (μ : DilationLaw A E)

/-- The averaged ideal experiment, with the draw shared by both calls. -/
theorem postprocess_average (ρ : State ((Fin 2 × T) × S)) :
    ((finish T E).prod (Channel.idChannel S)).applyState
      (μ.average (intervene E B)
        (((prepare φ).prod (Channel.idChannel S)).applyState ρ)) =
      ((qSwitch A B).prod (Channel.idChannel S)).applyState ρ := by
  apply State.ext
  rw [DilationLaw.map_average]
  simp_rw [postprocess_draw φ A B]
  simp

/-- Joint-test error bound implies the complete switch error bound for
every finite spectator. The physical implementation Γ need only meet the
joint guarantee at this particular intervention. -/
theorem transfer
    (Γ : Channel (T × (Fin 2 × T)) ((T × E) × ((Fin 2 × T) × E))) (ε : ℝ)
    (h : JointErrorAt μ (intervene E B) Γ ε) :
    ∀ (S : Type) [Fintype S] [DecidableEq S],
      Channel.AncillaTraceDistanceBound (r := S)
        ((finish T E).comp (Γ.comp (prepare φ))) (qSwitch A B) ε := by
  intro S _ _ ρ
  rw [Wires.prod_id_comp_applyState, Wires.prod_id_comp_applyState,
    ← postprocess_average φ A B μ ρ]
  exact (Channel.normalizedTraceDistance_applyState_le _ _ _).trans
    (h S (((prepare φ).prod (Channel.idChannel S)).applyState ρ))

end ABA

end

end QuantumSwitch
