import Accuracy.Optimal.Shared.BPrice.Carry

/-! # B-test compression to the non-star private emission at each old bank -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript PhysicalPlan

variable (Q : CMatrix (Fin k)) (e : Bit) (X Y : CMatrix (Fin k))

def filtered := (3:ℂ)⁻¹ • move e e (X ⊗ₖ (Q * Y * Q))

theorem compression (h : Qᴴ = Q) :
    Iso.back (successB Q none) (move e e (X ⊗ₖ Y)) = filtered Q e X Y := by
  rw [Iso.back,successB,ite_eq_right (by decide),filterY,Matrix.conjTranspose_smul,
    groups_adjoint,Matrix.conjTranspose_kronecker,h,Matrix.conjTranspose_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,groups_move,move_groups,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    smul_smul,filtered,Complex.star_def,conj_bell,bell_sq]
  norm_num

theorem record_pull [NeZero k] (D : Bank k K) (V : BankValue k K R) :
    (Setting.routeB D R).pull (stripCell e e X Y) V =
      (Matrix.fromBlocks (filtered D.By e X Y) 0 0 (0 : CMatrix Unit)) ⊗ₖ V D := by
  rw [Setting.pull_B,stripCell,expose_none]
  simp only [zero_smul,Finset.sum_const_zero,add_zero,zero_add,testEffect]
  rw [shutter_kept,expose_some,keepRaw_back,compression]
  exact (D (byKey K)).alive.proj.isSelfAdjoint

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))
  (F : Frames k K) (n : (S.staged C a).tapes.mid s) (b : Bit)

theorem record_part (j : (S.staged C a).tapes.mid s) :
    part (Iso.back ((S.staged C a).tapes.B s)
      (stripCell e e X Y ⊗ₖ (1 : CMatrix ((S.staged C a).tapes.live s.succ)))) n j =
      if n = j then effective (filtered (S.activeY C a s n) e X Y) else 0 := by
  let W := S.openedMid (Setting.select q a) s
  apply W.epoch.step_fresh W.second
  change (Setting.routeB _ R).pull (stripCell e e X Y) (fun _ => 1) =
    (Matrix.fromBlocks (filtered (((S.saved (Setting.select q a) (atB s)).mid s n).By)
      e X Y) 0 0 (0 : CMatrix Unit)) ⊗ₖ _
  erw [S.saved_B]
  exact record_pull _ _ _ _ _

theorem record_response (A D : Box k K) (j : (S.staged C a).tapes.mid s)
    (x y : ((S.staged C a).deck.gate s).firstWire) :
    response S C a s A D (stripCell e e X Y) (x,n) (y,j) =
      if n = j then
        (((S.staged C a).deck.gate s).relay
          (mixed A (screenRecord (filtered (S.activeY C a s n) e X Y) D))) x y
      else 0 := by
  unfold response
  dsimp only
  rw [Round.second_cross,record_part]
  by_cases h : n = j
  · rw [ite_eq_left h,ite_eq_left h]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    have hh : changeRecord (T := Device k K) (0 : CMatrix (Env k K)) D = 0 := by
      funext i; simp [changeRecord]
    rw [hh,map_zero,Matrix.zero_kronecker,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply]

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
