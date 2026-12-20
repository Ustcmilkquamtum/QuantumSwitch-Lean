import Accuracy.TwoSidedCorrection.OrthogonalNoise
import QuantumSwitch.Channels.Hybrid

/-!
# Operational error of a compressed isometry

The trace norm in (114) uses the full joint output. The operational
channel convention uses half that norm, on any finite reference.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix QIT Wires
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  [DecidableEq α] [DecidableEq β] [DecidableEq κ]

theorem projected_bound (V : ReferenceIsometry α (β × κ)) (S : ReferenceIsometry α β)
    {v : κ → ℂ} (hv : ∑ q, star (v q) * v q = 1) :
    CompleteBound V.outputChannel (Channel.ofReferenceIsometry S)
      (2 * ‖projected V.matrix v - S.matrix‖) := by
  intro R _ _ ρ
  have h := joint_error_withRef (projected V.matrix v) S.matrix (noise V.matrix v)
    ρ.matrix ρ.pos ρ.trace_eq_one S.isometry (noise_complete V.isometry hv)
  rw [reference_noise V.matrix hv] at h
  change (1/2 : ℝ) * traceNorm (((V.outputChannel.prod (Channel.idChannel R)).map ρ.matrix) -
    (((Channel.ofReferenceIsometry S).prod (Channel.idChannel R)).map ρ.matrix)) ≤ _
  rw [prod_id_isometry, prod_id_ofKraus R _ (outputChannel_slices V)]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1/2)).trans ?_
  exact le_of_eq (by ring)

end

end QuantumSwitch.Accuracy.TwoSided.Routing
