import Accuracy.Optimal.Precision.ViewA

/-! # The output wave at a fixed value of the common A frame -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ} [NeZero k] [NeZero K]

open Shared Shared.ColumnSite
namespace Setting
variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

theorem regroup_mul (v : Tape k q × S.SeeAll C a → ℂ) (u : Tape k q × S.Rest C a) :
    (((1 : CMatrix (Tape k q)) ⊗ₖ S.regroup C a) *ᵥ v) u =
      v (u.1,S.identifyRest C a u.2) := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  simp [regroup,Iso.perm,Matrix.one_apply,ite_mul,Finset.sum_ite_irrel]
  exact congrFun (Matrix.one_mulVec (fun x : S.SeeAll C a => v (u.1,x)))
    (S.identifyRest C a u.2)

theorem takeOut_close (f : Trace C × External k K → ℂ) (u : Tape k q × S.Rest C a) :
    S.takeOut C a ((S.capture C a).close f) u =
      (S.campaign a).store (S.start a) f (u.1,S.identifyRest C a u.2) := by
  change (S.capture C a).close f ((S.dropTape C a).symm u) = _
  rw [Capture.close,Fintype.sum_prod_type]
  simp [capture,Recording.capture,Recording.store,dropTape,identifyRest,
    Iso.perm,Matrix.one_apply,ite_mul]

variable (p : Trial K) (w : World k K)

theorem field_eq : S.fixedField C a p w =
    fun V => ((1 : CMatrix (Tape k q)) ⊗ₖ S.regroup C a) *ᵥ S.allField C a p w V := by
  funext V u
  rw [regroup_mul]
  change S.takeOut C a ((S.capture C a).close
    (fun e => runVec (source C S.G S.O (World.frames (Function.update w (World.A K) V)))
      (input k p) e.1 e.2)) u = _
  rw [takeOut_close,insertA_frame,allField,Recording.watched]
  have hd : ∀ A : Trace C → CMatrix (WireOut k K), decode A p (1 : CMatrix (External k K)) =
      fun e => runVec A (input k p) e.1 e.2 := by
    intro A; funext e; rw [decode,Matrix.one_mulVec]
  erw [hd]

theorem field_deriv (V : Basis k) (c e : Bit) (m : Pair k) :
    (fun y => Haar.D (c,m.1) (e,m.2) (fun U => S.fixedField C a p w U y) V) =
      S.takeOut C a ((((S.capture C a).wave S.G S.O p).pulse (World.A K) c e m)
        (Function.update w (World.A K) V)) := by
  funext y
  exact congrFun (((((S.capture C a).wave S.G S.O p).law (World.A K) c e m
    ((S.dropTape C a).symm y)).localD w).deriv) V

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
