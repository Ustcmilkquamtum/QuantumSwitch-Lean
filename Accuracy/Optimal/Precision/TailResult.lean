import Accuracy.Optimal.Precision.Endpoints.Average

/-! # Ordered and reverse endpoints in the physical circuit -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ} [NeZero k] [NeZero K]

open Head World Target PhysicalPlan

namespace Setting

variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

theorem tail_rows (s : SlotScale q k) {D : ℝ} (hD : 0 ≤ D) (h : S.OrderedBounds C a D) :
    S.TailRows C a (D * scale k q) := by
  constructor
  · have hf : (S.paid C a 0 1).flip = S.paid C a 1 0 := (S.staged C a).marks_flip _ _ _ _
    rw [hf]
    exact lens_cost S C a s hD (S.paid C a 1 0).ordered (a,0,0)
      (fun w m => S.orderedFree C a 1 0 m Finset.univ (S.state C a (frames w) (a,0,0)))
      (h.ordered _ _ _ _ (by decide)) (fun _ m => S.ordered_action C a 1 0 m _) (side a) 0
  · exact lens_cost S C a s hD (S.paid C a 0 1).reverse (a,1,1)
      (fun w m => S.reverseFree C a 0 1 m Finset.univ (S.state C a (frames w) (a,1,1)))
      (h.reverse _ _ _ _ (by decide)) (fun _ m => S.reverse_action C a 0 1 m _) (back a) 1
end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
