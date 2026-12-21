import Accuracy.Optimal.Precision.AveragedCost
import Accuracy.Optimal.Precision.Reduction

/-! # Averaged squared costs for sums of physical vectors -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

theorem weight_minus_le {X : Type} [Fintype X] (u v : X → ℂ) :
    weight (u-v) ≤ 2*(weight u + weight v) := by
  have hv : weight (-v) = weight v := by simp [weight]
  rw [sub_eq_add_neg]
  simpa only [hv] using weight_add_le u (-v)

namespace CostsAtMost

variable {q : ℕ} [NeZero k] {X : Type} [Fintype X]
  {x y : World k K → X → ℂ} {a b : ℝ}

theorem plus (hx : CostsAtMost (fun w => weight (x w)) (a*scale k q))
    (hy : CostsAtMost (fun w => weight (y w)) (b*scale k q)) :
    CostsAtMost (fun w => weight (x w+y w)) ((2*(a+b))*scale k q) := by
  rw [mul_assoc,add_mul]
  exact hx.merge hy (fun _ => weight_add_le _ _) (by norm_num)

theorem minus (hx : CostsAtMost (fun w => weight (x w)) (a*scale k q))
    (hy : CostsAtMost (fun w => weight (y w)) (b*scale k q)) :
    CostsAtMost (fun w => weight (x w-y w)) ((2*(a+b))*scale k q) := by
  rw [mul_assoc,add_mul]
  exact hx.merge hy (fun _ => weight_minus_le _ _) (by norm_num)

theorem project (hx : CostsAtMost (fun w => weight (x w)) a)
    {P : CMatrix X} (hp : IsStarProjection P) :
    CostsAtMost (fun w => weight (P *ᵥ x w)) a := by
  refine hx.reduce fun w => ?_
  simpa only [one_mul] using
    Bound.projection P hp.isSelfAdjoint hp.isIdempotentElem.eq (x w)

end CostsAtMost

end QuantumSwitch.Accuracy.Optimal.Precision
