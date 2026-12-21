import Accuracy.Optimal.Precision.OrderedScalar
import Accuracy.Optimal.Precision.OrderedTests
import Accuracy.Optimal.Precision.OrderedBounds
import Accuracy.Optimal.Precision.CommonBills
import Accuracy.Optimal.Precision.AggregateCaps

/-! # Uniform bounds for the two ordered free transfers -/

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

theorem ordered_bounds {H D W U : ℝ} {P Q : CMatrix (Tape k q)}
    (h : S.Large) (hH : 1 ≤ H) (hD : 1 ≤ D) (hW : 1 ≤ W) (hU : 1 ≤ U)
    (g : S.Sector C a false 1 H P Q) (d : S.BLocal C a D)
    (w : S.HasSignedRows C a W) (u : S.HasRows C a U) :
    S.OrderedBounds C a (orderPrice (‖fee K S.B‖^2) H D W U) := by
  constructor
  · intro p i j T hj
    have hb := (S.common_u C a i j p Finset.univ T w hj).mul
      (show 0 ≤ D/k by positivity)
    exact (hb.reduce fun z =>
      S.ordered_tests C a (frames z) i j _ hj (S.state_initial C a (frames z) p) T hD d).mono
      (h.size.ordered_est (sq_nonneg _) hH hD hW hU T)
  · intro p i j T hj
    have hx := S.common_a C a i j p Finset.univ T u hj
    have hy := CostsAtMost.uniform (fun z : World k K =>
      S.ref_a_total C a (frames z) i j p T h hH g hj)
    have hb := (hx.add hy).mul (show 0 ≤ D/(k:ℝ)^4 by positivity)
    apply CostsAtMost.mono _ (h.size.reverse_est (sq_nonneg _) hH hD hW hU T)
    refine hb.reduce fun z => ?_
    have hz := S.reverse_tests C a (frames z) i j _ hj (S.state_initial C a (frames z) p) T hD d
    simp only [sideBill,Finset.sum_add_distrib] at hz
    exact hz

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
