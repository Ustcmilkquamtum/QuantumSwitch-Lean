import Accuracy.Optimal.Precision.StageBound
import Accuracy.Optimal.Precision.LinkAtom

/-!
# A history-diagonal expression for the last B pullback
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

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (t : Fin q) (g : Pair k) (b : Tag K)

abbrev activeY (n : (S.staged C a).tapes.mid t) :=
  (((S.remembered C a) t).mid t n).By

def chargeB (n : (S.staged C a).tapes.mid t) :=
  traceRatio (S.activeY C a t n) •
    ((S.staged C a).deck.gate t).relay (firstStage (S.activeY C a t n) 0 1 g b)

def diagB :
    CMatrix (((S.staged C a).deck.gate t).firstWire × (S.staged C a).tapes.mid t) :=
  Matrix.of fun x y => if x.2 = y.2 then S.chargeB C a t g b x.2 x.1 y.1 else 0

def localB : CMatrix ((S.staged C a).mid t) :=
  referee (columnUnit g) (t.val+1) t.val ⊗ₖ S.diagB C a t g b

def retainB : Matrix (S.Evidence C a) ((S.staged C a).mid t) ℂ :=
  (S.law C a F).between t

def rebate : CMatrix (S.Evidence C a) :=
  S.retainB C a F t * S.localB C a t g b * (S.retainB C a F t)ᴴ

theorem priceY (n : (S.staged C a).tapes.mid t) :
    ‖traceRatio (S.activeY C a t n)‖ ≤ 4 := by
  apply LocalBound.trace_ratio
  let W := S.openedMid (select q a) t
  have h := S.trace (W.epoch.bank n.1) (W.allowed t.isLt t.isLt.le n.1)
  change _ ≤ ((S.saved (select q a) (atB t)).mid t n).By.trace.re
  erw [S.saved_B]
  exact h

theorem chargeB_bound (n : (S.staged C a).tapes.mid t) :
    Bound 16 (S.chargeB C a t g b n) := by
  have hp : IsStarProjection (S.activeY C a t n) :=
    (((S.remembered C a) t).mid t n (byKey K)).alive.proj
  refine ((((S.staged C a).deck.gate t).relay_bound (by norm_num : (0:ℝ) ≤ 1)
    (LocalBound.stage _ hp b 0 1 g)).scalar _).mono ?_
  nlinarith [S.priceY C a t n,norm_nonneg (traceRatio (S.activeY C a t n))]

theorem diagB_bound : Bound 16 (S.diagB C a t g b) :=
  LocalBound.block _ (S.chargeB_bound C a t g b)

theorem localB_bound : Bound 16 (S.localB C a t g b) := by
  have hr : Bound 1 (referee (columnUnit g) (t.val+1) t.val) :=
    (LocalBound.unitEntry_bound g).tensor_left.tensor_left
  simpa only [one_mul] using!
    LocalBound.tensor hr (S.diagB_bound C a t g b) (by norm_num)

theorem rebate_bound : Bound 16 (S.rebate C a F t g b) :=
  LocalBound.place (U := S.retainB C a F t) (V := S.retainB C a F t)
    ((S.law C a F).between_iso t) ((S.law C a F).between_iso t)
    (by norm_num) (S.localB_bound C a t g b)

def diagonalCoef (G : Geometry k) (O : Angles k K) (l m : Pair k) (b : Tag K) :=
  ((k:ℂ)⁻¹)^2 * mixUnit (linkMetric G O b) l m

theorem traceB_fixed :
    S.traceB C a 0 1 t l g (boxB F) (fixedB S.G S.O F 0 1 m) =
      ∑ b, diagonalCoef S.G S.O l m b • S.diagB C a t g b := by
  ext ⟨x,n⟩ ⟨y,j⟩
  erw [S.traceB_entry C a 0 1 t l g _ _ x y n j]
  by_cases h : n = j
  · rw [ite_eq_left h,World.pull_fixedB,map_sum]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_smul,chargeB,diagB,
      Matrix.of_apply,ite_eq_left h,energy_forward,diagonalCoef,mixUnit,activeY]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · simp only [Matrix.sum_apply,Matrix.smul_apply,diagB,Matrix.of_apply,ite_eq_right h,
      smul_zero,Finset.sum_const_zero]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
