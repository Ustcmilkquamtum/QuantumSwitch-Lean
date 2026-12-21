import Accuracy.Optimal.Precision.PlanPulse

/-!
# Normalization of the two-tape state with a retained reference
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript World

namespace PhysicalPlan

variable {q : ℕ} {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
  (L : PhysicalPlan C P d)
  [NeZero k] [NeZero K] (G : Geometry k) (O : Angles k K)
  (F : Frames k K) (p : Trial K)


omit [NeZero k] [NeZero K] in
theorem seed_weight (v : Fin k → L.deck.live 0 → ℂ) :
    weight (L.seed v) = ∑ i, weight (v i) := by
  let _ : Unique (Tape k (0 : Fin (q+1)).val) :=
    ⟨⟨Fin.elim0⟩,fun _ => funext fun i => Fin.elim0 i⟩
  change weight (fun u : (Tape k 0 × Tape k 0 × Fin k) × L.deck.live 0 × L.tapes.live 0 =>
    v u.1.2.2 u.2.1 * (if u.2.2 = L.tapes.start then 1 else 0)) = _
  simp [weight,Fintype.sum_prod_type,apply_ite (‖·‖),ite_pow]

omit [NeZero K] in
theorem start_weight :
    weight (L.seed (L.start p)) = 1 := by
  rw [seed_weight]
  simp only [start,iso_weight L.deck.first_iso]
  exact (weight_prod_right (input k p)).symm.trans (initial_weight _ _ _)

include L in
theorem field_weight :
    weight ((P.capture d C).emit p (source C G O F)) = 1 := by
  rw [L.ordinary G O F p]
  exact ((L.plan G O F).output_weight _).trans (L.start_weight p)

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
