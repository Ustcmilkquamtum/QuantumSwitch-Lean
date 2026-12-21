import Accuracy.Optimal.Precision.LivePull
import Accuracy.Optimal.Precision.Spool

/-!
# Removing the private B update and pulling back the A potential

The B update may use any classical history. For a potential on the
A memories the only needed identity is preservation by B. The A
estimate and the A cross terms are local matrix statements.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped MatrixOrder ComplexOrder Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 650000

variable {X Y M N L : Register}

namespace Round

variable (P : Round (Device k K) X Y)

def opened (A : Box k K) (I : ADevice k K M N) :
    Matrix (Release k × P.firstWire × N) (X × M) ℂ :=
  Iso.perm (Live.process (Y := P.firstWire) (N := Register.of (Release k × N))
    (P.firstCall A) I) (Path.switch _ _ _) (Equiv.refl _)

def closed (B : Box k K) (J : BDevice k K N L) :
    Matrix (Y × L) (P.firstWire × N) ℂ :=
  Live.process (X := P.firstWire) (P.secondCall B) J

theorem interaction_parts (A B : Box k K) (I : ADevice k K M N) (J : BDevice k K N L) :
    P.interaction A B I J = ((1 : CMatrix (Release k)) ⊗ₖ P.closed B J) * P.opened A I := by
  ext ⟨r,y,l⟩ ⟨x,m⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [Matrix.one_apply,ite_mul,Finset.sum_ite_irrel]
  exact (collect_pair (fun z e => P.firstCall A e z x)
    (fun z f => P.secondCall B f y z)
    (fun n e => I (r,n) (e,m)) (fun n f => J l (f,n))).symm

theorem firstCall_iso {A : Box k K} (ha : innerStep (T := Device k K) A A = 1) :
    ∑ e, (P.firstCall A e)ᴴ * P.firstCall A e = 1 := by
  have h := Live.extend_iso (A := Device k K) (B := Device k K) (Y := P.firstWire)
    (D := A) (P := P.U) (Q := (1 : CMatrix P.firstWire)) P.R ha P.isoU (by simp)
  simpa [Live.extend,firstCall] using h

theorem opened_back (A : Box k K) (I : ADevice k K M N)
    (R : CMatrix (Release k)) (U : CMatrix N) :
    Iso.back (P.opened A I) (R ⊗ₖ ((1 : CMatrix P.firstWire) ⊗ₖ U)) =
      Live.response (M := M) (Y := P.firstWire) (P.firstCall A) (Iso.back I (R ⊗ₖ U)) := by
  have h : R ⊗ₖ ((1 : CMatrix P.firstWire) ⊗ₖ U) =
      Iso.perm ((1 : CMatrix P.firstWire) ⊗ₖ (R ⊗ₖ U))
        (Path.switch _ _ _) (Path.switch _ _ _) := by
    ext i j
    exact mul_left_comm _ _ _
  rw [opened,h,Iso.back_perm,Live.process_back]
  rfl

theorem interaction_back (A : Box k K) {B : Box k K} (hb : innerStep (T := Device k K) B B = 1)
    (I : ADevice k K M N) {J : BDevice k K N L} {U : CMatrix N} {V : CMatrix L}
    (hj : Iso.back J V = (1 : CMatrix (Env k K)) ⊗ₖ U) (R : CMatrix (Release k)) :
    Iso.back (P.interaction A B I J) (R ⊗ₖ ((1 : CMatrix Y) ⊗ₖ V)) =
      Live.response (M := M) (Y := P.firstWire) (P.firstCall A) (Iso.back I (R ⊗ₖ U)) := by
  have h : Iso.back (P.closed B J) ((1 : CMatrix Y) ⊗ₖ V) =
      (1 : CMatrix P.firstWire) ⊗ₖ U := by
    rw [closed,Live.process_back,hj]
    exact Live.response_id (X := P.firstWire) (P.secondCall_iso hb) _
  rw [interaction_parts,Iso.back_comp,Iso.back_kronecker,h,
    show Iso.back (1 : CMatrix (Release k)) R = R by simp [Iso.back], opened_back]

theorem interaction_le {A B : Box k K}
    (ha : innerStep (T := Device k K) A A = 1) (hb : innerStep (T := Device k K) B B = 1)
    {I : ADevice k K M N} {J : BDevice k K N L}
    {W : CMatrix M} {U : CMatrix N} {V : CMatrix L} {R : CMatrix (Release k)}
    (hi : Iso.back I (R ⊗ₖ U) ≤ (1 : CMatrix (Env k K)) ⊗ₖ W)
    (hj : Iso.back J V = (1 : CMatrix (Env k K)) ⊗ₖ U) :
    Iso.back (P.interaction A B I J) (R ⊗ₖ ((1 : CMatrix Y) ⊗ₖ V)) ≤
       (1 : CMatrix X) ⊗ₖ W := by
  rw [P.interaction_back A hb I hj]
  exact (Live.response_mono _ hi).trans_eq (Live.response_id (Y := P.firstWire)
    (P.firstCall_iso ha) _)

end Round

end QuantumSwitch.Accuracy.Optimal.Precision
