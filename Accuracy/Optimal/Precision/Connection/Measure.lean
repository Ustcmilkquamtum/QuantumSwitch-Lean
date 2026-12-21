import Accuracy.Optimal.Shared.LinkCost
import Accuracy.Optimal.Precision.Dilation
import Accuracy.Optimal.Precision.LinkRows
import Accuracy.Optimal.Precision.ALocal

/-! # Realizing the diagonal quadratic form as the norm of a sliced wave -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared World Film
namespace Connection

variable {k K q R : ℕ}

variable {X : Type} [Fintype X] [DecidableEq X] [NeZero k]
variable (x : Wave k K X) (c e : Bit) (G : Geometry k) (O : Angles k K)
  (M : Fin k → CMatrix (WireOut k K × X)) (w : World k K)

theorem component (i : Fin k) :
    (fun y => x.sliced c e G O (stack M) w (i,y)) =
      ∑ j, M j *ᵥ x.links c e G O (i,j) w := by
  funext y
  simp only [Wave.sliced,ContinuousMap.sum_apply,Finset.sum_apply,
    Film.act_at ((Matrix.single _ _ _) ⊗ₖ _),Link.project_single,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

theorem read_pair {L : Fin k → Fin k → CMatrix (WireOut k K × X)}
    (h : ∀ i j, (M i)ᴴ * M j = L i j) :
    testPair L (fun m => x.links c e G O m w) =
      weight (x.sliced c e G O (stack M) w) := by
  rw [weight_prod,testPair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [testLine_gram M h,component]


end Connection

end QuantumSwitch.Accuracy.Optimal.Precision
