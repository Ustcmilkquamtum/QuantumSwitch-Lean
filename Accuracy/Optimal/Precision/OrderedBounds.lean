import Accuracy.Optimal.Precision.AveragedCost
import Accuracy.Optimal.Precision.SectorTail

/-! # Bounds for the two orders of the free row, and their endpoints -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

structure OrderedBounds (D : ℝ) : Prop where
  ordered : ∀ (p : Trial K) (c e : Bit) (I : Finset (Fin q)), c ≠ e →
    CostsAtMost (fun w => ∑ m, weight
      (S.orderedFree C a c e m I (S.state C a (frames w) p)))
      (D*k*load q k*(k+load q k))
  reverse : ∀ (p : Trial K) (c e : Bit) (I : Finset (Fin q)), c ≠ e →
    CostsAtMost (fun w => ∑ m, weight
      (S.reverseFree C a c e m I (S.state C a (frames w) p)))
      (D*k*load q k*(k+load q k))

structure TailRows (T : ℝ) : Prop where
  sideRow : (Film.act (MarkArray.endpoint (S.paid C a 0 1).flip.ordered)
    ((S.capture C a).readSide S.G S.O a 0)).mass ≤ T
  backRow : (Film.act (MarkArray.endpoint (S.paid C a 0 1).reverse)
    ((S.capture C a).readBack S.G S.O a 1)).mass ≤ T

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
