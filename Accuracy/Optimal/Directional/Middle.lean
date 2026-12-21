import Accuracy.Optimal.Directional.External

/-!
# The cut immediately after the A call

A full step of the chain includes a following B call. This file cuts
the step at the actual A output instead. The remainder acts isometrically
on the outside systems, so the released tape is exactly the same.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

variable {X Y E N L : Register}

theorem close_iso (P : Round (Device k K) X Y) {D : Box k K}
    (hd : innerStep (T := Device k K) D D = 1)
    {J : BDevice k K N L} (hj : Jᴴ * J = 1) :
    (P.closed D J)ᴴ * P.closed D J = 1 := by
  have he : Iso.back (P.closed D J) ((1 : CMatrix Y) ⊗ₖ (1 : CMatrix L)) =
      (1 : CMatrix P.firstWire) ⊗ₖ (1 : CMatrix N) := by
    rw [Round.closed,Live.process_back,Iso.back_one hj,← Matrix.one_kronecker_one]
    exact Live.response_id (X := P.firstWire) (P.secondCall_iso hd) _
  rw [Matrix.one_kronecker_one,Matrix.one_kronecker_one,Iso.back,Matrix.mul_one] at he
  exact he

theorem extend_step {T D A C : Type} [Fintype T] [DecidableEq T] [Fintype D]
    [DecidableEq D] [Fintype A] [Fintype C]
    {B : Type} (new : T → D) (M : Matrix (D × A) C ℂ) (N : Matrix B A ℂ)
    (before : T → C → ℂ) (p : T) (b : B) :
    (∑ x, (((1 : CMatrix D) ⊗ₖ N) * M) (new p,b) x * before p x) =
      (((1 : CMatrix T) ⊗ₖ N) *ᵥ
        (fun w => ∑ x, M (new w.1,w.2) x * before w.1 x)) (p,b) := by
  simp [Matrix.mulVec,dotProduct,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    Matrix.kroneckerMap_apply,ite_mul,Finset.sum_ite_irrel,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

variable [NeZero k] [NeZero K] {R : ℕ}
    (S : Setting k K q R) (a : Tag K)
    (P : Deck (Device k K) X Y E q) (F : Frames k K)
    (r : P.live 0 → ℂ) (U : Basis k) (s : Fin q)

abbrev middleSpace (s : Fin q) :=
  (P.gate s).firstWire.tensor ((S.campaign a).mid s)

/-- The new test is the last symbol of the tape. -/
def afterA (w : Tape k s.succ.val × middleSpace S a P s) : ℂ :=
  ∑ x : (P.live s.castSucc).tensor ((S.campaign a).live s.castSucc),
    (P.gate s).opened (boxA S.G S.O {F with VA := U}) ((S.campaign a).A s)
      (w.1 (Fin.last s.val),w.2) x *
      prefixVector S a P F r U s.castSucc (fun i => w.1 i.castSucc,x)

theorem afterB :
    prefixVector S a P F r U s.succ =
      ((1 : CMatrix (Tape k s.succ.val)) ⊗ₖ
      (P.gate s).closed (boxB F) ((S.campaign a).B s)) *ᵥ afterA S a P F r U s := by
  funext w
  rw [prefixVector,Chain.state_succ]
  have hs : (procedure S a P F r).step s U =
      ((1 : CMatrix (Release k)) ⊗ₖ
        (P.gate s).closed (boxB F) ((S.campaign a).B s)) *
        (P.gate s).opened (boxA S.G S.O {F with VA := U}) ((S.campaign a).A s) :=
    (P.gate s).interaction_parts _ _ _ _
  rw [hs]
  exact extend_step (T := Tape k s.succ.val) (C := (procedure S a P F r).X s.castSucc)
    (A := middleSpace S a P s) (B := (procedure S a P F r).X s.succ)
    (fun w => w (Fin.last s.val))
    ((P.gate s).opened (boxA S.G S.O {F with VA := U}) ((S.campaign a).A s))
    ((P.gate s).closed (boxB F) ((S.campaign a).B s))
    (fun w x => prefixVector S a P F r U s.castSucc (fun i => w i.castSucc,x)) w.1 w.2

theorem middle_same : SameTape (X := middleSpace S a P s) (afterA S a P F r U s)
    (prefixVector S a P F r U s.succ) := by
  rw [afterB]
  exact SameTape.isometry _ _ (close_iso _ (boxB_iso F) ((S.campaign a).isoB s))

theorem afterA_conclusions {c H : ℝ} (G : Geometry k) (O : Angles k K)
    (hc : 0 < c) (hc' : c ≤ 1/2) (hH : 1 ≤ H) (hO : CalibrationCode O c H)
    (hL : 1 ≤ load q k) (hr : weight r = 1) :
    Conclusions (X := middleSpace (setup G O hc hc' hH hO hL) a P s)
      (afterA (setup G O hc hc' hH hO hL) a P F r U s) (load q k)
      (constant K c H) (Double.rate K c H) (Double.rate K c H + 4) (theta H) (slope H) :=
  (middle_same _ a P F r U s).symm.conclusions
    (conclusions G O hc hc' hH hO hL a P F r hr U s.succ)

end QuantumSwitch.Accuracy.Optimal.Directional
