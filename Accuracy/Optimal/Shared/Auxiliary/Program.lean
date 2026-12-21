import Accuracy.Optimal.Shared.Auxiliary.Submitted

/-!
# A finite adaptive program on arbitrary spectator spaces

The constructor `branch` includes arbitrary external isometries and
Kraus instruments. Its label can determine the future program and
external dimension. A failed preliminary test can use `skip`, whereas a
successful one can use `send`. The measurement result at a submission
can also determine the entire continuation.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Young
namespace Retirer

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {m n q R : ℕ} {Q : CMatrix T} {d : Bool} {X : Register} {P : Retirer T R}

inductive Program (P : Retirer T R) (d : Bool) :
    ℕ → ℕ → ℕ → CMatrix T → Register → Type 1
  | stop {q m n : ℕ} {Q : CMatrix T} {X : Register} : Program P d q m n Q X
  | skip {q m n : ℕ} {Q : CMatrix T} {X : Register} (tail : Program P d q m n Q X) :
      Program P d (q+1) m n Q X
  | branch {q m n : ℕ} {Q : CMatrix T} {X I : Register}
      (Y : I → Register) (A : ∀ i, Matrix (Y i) X ℂ)
      (total : ∑ i, (A i)ᴴ * A i = 1)
      (tail : ∀ i, Program P d q m n Q (Y i)) :
      Program P d q m n Q X
  | send {q m n : ℕ} {Q : CMatrix T} {X : Register}
      (tail : ∀ r : P.Label n,
        Program P d q (m+r.isTest.toNat) ((P.rule n).routeLen r)
          (post (P.rule n) d Q r) (remains T X r.isTest)) :
      Program P d (q+1) m n Q (Register.of (X × T))

abbrev Test (T : Type) := ∀ m, CMatrix (Words m T)

def localOp (T : Type) [DecidableEq T] (m n : ℕ) {X Y : Register}
    (A : Matrix Y X ℂ) : Matrix (Wires T Y m n) (Wires T X m n) ℂ :=
  (A ⊗ₖ (1 : CMatrix (Words m T))) ⊗ₖ (1 : CMatrix (Words n T))

namespace Program

def pull (ph pa : ℝ) (f : Test T) : {q m n : ℕ} → {Q : CMatrix T} → {X : Register} →
    P.Program d q m n Q X → CMatrix (Wires T X m n)
  | _,m,n,Q,X,.stop => factor X (f m) (retained n R Q)
  | _,_,_,_,_,.skip p => p.pull ph pa f
  | _,m,n,_,_,.branch _ A _ p =>
      ∑ i, (localOp T m n (A i))ᴴ * (p i).pull ph pa f * localOp T m n (A i)
  | _,m,_,Q,_,.send (X:=X) p =>
      ∑ r, (P.submit X m ph pa Q r)ᴴ * (p r).pull ph pa f * P.submit X m ph pa Q r

end Program

end Retirer

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
