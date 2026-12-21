import Accuracy.Optimal.Precision.EpochPay

/-!
# Vanishing pullbacks of the private marks

The uncompressed B mark is controlled by the old bank. This allows
the pullback to be performed separately at each old history label.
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

namespace Round

variable {X Y : Register} (P : Round (Device k K) X Y)

def relay : CMatrix (Port k K) →ₗ[ℂ] CMatrix P.firstWire where
  toFun D := P.Vᴴ * (D ⊗ₖ (1 : CMatrix P.S)) * P.V
  map_add' D E := by rw [Matrix.add_kronecker,Matrix.mul_add,Matrix.add_mul]
  map_smul' z D := by rw [Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul]; rfl

end Round

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

abbrev law := (S.staged C a).plan S.G S.O F

abbrev traceB (A D : Box k K) :=
  Live.cross (X := ((S.staged C a).deck.gate s).firstWire)
    (((S.staged C a).deck.gate s).secondCall A)
    (((S.staged C a).deck.gate s).secondCall D)
    ((S.staged C a).bEffect (S.remembered C a) c e s l m)

theorem traceB_entry (A D : Box k K)
    (x y : ((S.staged C a).deck.gate s).firstWire)
    (n j : (S.staged C a).tapes.mid s) :
    S.traceB C a c e s l m A D (x,n) (y,j) =
      if n = j then
        (((S.staged C a).deck.gate s).relay
          (mixed A (screenRecord (bearing (((S.remembered C a) s).mid s n).By c e l m) D))) x y
      else 0 := by
  rw [traceB,Round.second_cross,S.partB]
  by_cases h : n = j
  · rw [ite_eq_left h,ite_eq_left h]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    have hh : changeRecord (T := Device k K) (0 : CMatrix (Env k K)) D = 0 := by
      funext i; simp [changeRecord]
    rw [hh,map_zero,Matrix.zero_kronecker,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply]

theorem traceB_zero (h : c ≠ e) :
    S.traceB C a c e s l m (boxB F) (boxB F) = 0 := by
  ext ⟨x,n⟩ ⟨y,j⟩
  erw [S.traceB_entry C a c e s l m _ _ x y n j]
  simp only [bProbe_blind _ _ h,map_zero,Matrix.zero_apply,ite_self]

theorem mark_left (h : c ≠ e) :
    (S.law C a F).filtration.Mark (atA s) (attach C (S.campaign a)
      ((S.paid C a c e).left s l m) Z) := by
  rw [paid,show_left]
  apply (S.staged C a).realize_markA S.G S.O F s
  rw [left_cross,Live.cross_self,
    Round.firstCall_zero _ (S.silentA C a c e s l m h F),Matrix.kronecker_zero]

theorem mark_right (h : c ≠ e) :
    (S.law C a F).filtration.Mark (atB s) (attach C (S.campaign a)
      ((S.paid C a c e).right s l m) Z) := by
  rw [paid,show_right]
  apply (S.staged C a).realize_markB S.G S.O F s
  rw [right_cross]
  exact (congrArg (referee Z (s.val+1) s.val ⊗ₖ ·)
    (S.traceB_zero C a F c e s l m h)).trans (Matrix.kronecker_zero _)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
