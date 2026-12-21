import Accuracy.Optimal.Sectors.Prefix

/-! # Following the same B frame across the entire prefix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open Precision

set_option synthInstance.maxSize 32768
variable {K R : ℕ} [NeZero k] [NeZero K] {E : Register}

variable (J : Recording k K q) (D : Deck (Device k K) X Y E q)
  (d : J.live 0) (v : D.live 0 → ℂ)
  (G : Geometry k) (O : Angles k K) (F : Frames k K)

namespace Second

theorem poly_second (P : Round (Device k K) X Y)
    (r : Env k K) (y : Y) (x : P.firstWire) :
    Algebraic (fun V => P.secondCall (box F V) r y x) := by
  simp only [Round.secondCall,Matrix.mul_apply,Matrix.kroneckerMap_apply]
  exact Algebraic.sum _ fun i => (Algebraic.const _).mul
    (Algebraic.sum _ fun j => ((poly_box F _ _ _).mul (Algebraic.const _)).mul (Algebraic.const _))

theorem poly_interaction {M N W : Register} (P : Round (Device k K) X Y)
    (I : ADevice k K M N) (L : BDevice k K N W)
    (y : Release k × Y × W) (x : X × M) :
    Algebraic (fun g => P.interaction (boxA G O F) (box F g) I L y x) := by
  simp only [Round.interaction_parts,Round.closed,Live.process,Matrix.mul_apply,
    Matrix.kroneckerMap_apply,Matrix.of_apply]
  exact Algebraic.sum _ fun j => ((Algebraic.const _).mul (Algebraic.sum _
    fun e => (poly_second F P e _ _).mul (Algebraic.const _))).mul (Algebraic.const _)

def changed (g : CMatrix (Data k)) : Chain k q :=
  J.run D (fun _ => boxA G O F) (fun _ => box F g) (J.start D d v)

def beam (i : Fin (q+1)) : Field k i.val ((D.live i).tensor (J.live i)) :=
  fun g => (changed J D d v G O F g).state 1 i

theorem beam_step (g : CMatrix (Data k)) (s : Fin q) (o) :
    beam J D d v G O F s.succ g o =
      ∑ x : D.live s.castSucc × J.live s.castSucc,
        (D.gate s).interaction (boxA G O F) (box F g) (J.A s) (J.B s)
          (o.1 (Fin.last s.val),o.2) x *
        beam J D d v G O F s.castSucc g (fun i => o.1 i.castSucc,x) :=
  (changed J D d v G O F g).state_succ 1 s o

theorem beam_basis (V : Basis k) (i : Fin (q+1)) :
    beam J D d v G O F i V.val = (pair J D d v G O F true).state V i := by
  induction i using Fin.induction with
  | zero =>
    funext y
    exact ((changed J D d v G O F V.val).state_zero 1 y).trans
      ((pair J D d v G O F true).state_zero V y).symm
  | succ s ih =>
    funext y
    rw [beam_step,ih,box_basis]
    exact ((pair J D d v G O F true).state_succ V s y).symm

theorem beam_poly (i : Fin (q+1)) :
    ∀ o, Algebraic (fun g => beam J D d v G O F i g o) := by
  induction i using Fin.induction with
  | zero => exact fun y => Algebraic.const ((J.start D d v) y.2)
  | succ s ih =>
    intro y
    simp only [beam_step]
    exact Algebraic.sum _ fun x =>
      (poly_interaction G O F (D.gate s) (J.A s) (J.B s) _ x).mul (ih _)

theorem beam_bound (hv : weight v ≤ 1) {b : ℝ} (hb : 0 ≤ b) {g : CMatrix (Data k)}
    (hg : innerStep (T := Device k K) (box F g) (box F g) ≤ (1+b) • (1 : CMatrix (Port k K)))
    (i : Fin (q+1)) :
    weight (beam J D d v G O F i g) ≤ Real.exp (b*q) := by
  refine prefix_exp (P:=changed J D d v G O F g) (V:=1)
    ((seed_norm J D d v).le.trans hv) hb ?_ i
  exact fun s => pair_le (D.gate s) (boxA_iso G O F) hg (J.isoA s) (J.isoB s)

end Second

end QuantumSwitch.Accuracy.Optimal.Sectors
