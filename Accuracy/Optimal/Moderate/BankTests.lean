import Accuracy.Optimal.Moderate.DualBank

/-! # Accounting for the two measured test outcomes of a retiring memory -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared
open scoped MatrixOrder ComplexOrder Kronecker

variable {O : Type}

def tested : Routing O → Bool
  | .test | .testFail => true
  | _ => false

def failed : Routing O → Bool
  | .testFail => true
  | _ => false

inductive Selection
  | pass
  | fail
  | both

def Selection.includes (p : Selection) (r : Routing O) : Bool :=
  match p with
  | .pass => r.isTest
  | .fail => failed r
  | .both => tested r

namespace Thresholds

variable {k n : ℕ} [NeZero k] (R : Thresholds k)

def mark (p : Selection) (d : Bit) (z : Config k) : ∀ j : Job, R.Outcome z j → Bool
  | .first, r => decide (d = 0) && p.includes r
  | .second, r => decide (d = 1) && p.includes r
  | .idle, _ => false

def pick (n : ℕ) (p : Selection) : (R.instrument n).Pick :=
  fun d z _ f => R.mark p d z (taskAt f)

theorem paid_first (z : Config k) (C : Protocol k n) (i t s : Fin n)
    (u : Batch C (Memory z))
    (hu : stageX i ((1 : CMatrix (Fin k)) ⊗ₖ R.support z) u = u) :
    weight (three C t s u) ≤ 4 * ∑ r : z.1.Event R.first, if tested r then
      weight (three C t s (stageX i (leftPart (z.1.op r) (z.2.guard R.second)) u))
      else 0 := by
  rw [Routing.sum]
  simp only [tested,ite_true,Bool.false_eq_true,ite_false,Finset.sum_const_zero,add_zero]
  refine two_tests t s i u ?_ hu
  rw [leftPart_add,z.1.test_add,leftPart_scale]
  rfl

theorem paid_second (z : Config k) (C : Protocol k n) (i t s : Fin n)
    (u : Batch C (Memory z))
    (hu : stageX i ((1 : CMatrix (Fin k)) ⊗ₖ R.support z) u = u) :
    weight (three C t s u) ≤ 4 * ∑ r : z.2.Event R.second, if tested r then
      weight (three C t s (stageX i (rightPart (z.2.op r) (z.1.guard R.first)) u))
      else 0 := by
  rw [Routing.sum]
  simp only [tested,ite_true,Bool.false_eq_true,ite_false,Finset.sum_const_zero,add_zero]
  refine two_tests t s i u ?_ hu
  rw [rightPart_add,z.2.test_add,rightPart_scale]
  rfl

theorem actual_tests (n : ℕ) : (R.instrument n).Tests (R.pick n .both) := by
  intro z i d C t s u hu
  fin_cases d
  · exact R.paid_first z C i t s u hu
  · exact R.paid_second z C i t s u hu

end Thresholds


end QuantumSwitch.Accuracy.Optimal.Moderate
