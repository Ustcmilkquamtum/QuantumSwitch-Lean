import Accuracy.Optimal.Precision.Spool

/-!
# The private isometry and the physical path expansion
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 650000

variable {X Y E : Register} {q : ℕ}

abbrev PairEnv (k K : ℕ) := Env k K × Env k K
abbrev History (k K s : ℕ) := Path (PairEnv k K) s

def eraseEmpty (V U : Type) : Path U 0 × V ≃ V where
  toFun e := e.2
  invFun v := (Fin.elim0,v)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

namespace Recording

variable (R : Recording k K q)

def spool : (t : Fin (q+1)) →
    Matrix (Tape k t.val × R.live t) (History k K t.val × R.live 0) ℂ :=
  Fin.induction (motive := fun t =>
    Matrix (Tape k t.val × R.live t) (History k K t.val × R.live 0) ℂ)
    (Iso.perm (1 : CMatrix (R.live 0)) (eraseEmpty _ _) (eraseEmpty _ _))
    (fun s M => Spool.extend M (stitch (R.A s) (R.B s)))

theorem spool_succ (s : Fin q) :
    R.spool s.succ = Spool.extend (R.spool s.castSucc) (stitch (R.A s) (R.B s)) := by
  rw [spool,Fin.induction_succ]

theorem spool_iso (t : Fin (q+1)) : (R.spool t)ᴴ * R.spool t = 1 := by
  induction t using Fin.induction with
  | zero =>
    exact Iso.perm_iso (M := (1 : CMatrix (R.live 0))) (by simp)
      (eraseEmpty _ _) (eraseEmpty _ _)
  | succ s ih =>
    rw [spool_succ]
    exact Spool.extend_iso ih (stitch_iso (R.isoA s) (R.isoB s))

def privateMatrix (t : Fin (q+1)) (d : R.live 0) :
    Matrix (Tape k t.val × R.live t) (History k K t.val) ℂ :=
  Matrix.of fun p h => R.spool t p (h,d)

theorem privateMatrix_iso (t : Fin (q+1)) (d : R.live 0) :
    (R.privateMatrix t d)ᴴ * R.privateMatrix t d = 1 := by
  ext x y
  have h := congrArg (fun M : CMatrix (History k K t.val × R.live 0) => M (x,d) (y,d)) (R.spool_iso t)
  simpa [privateMatrix, Matrix.mul_apply,Matrix.one_apply] using h

theorem privateMatrix_succ (s : Fin q) (d : R.live 0) (t : Tape k (s.val+1))
    (l : R.live s.succ) (h : History k K (s.val+1)) :
    R.privateMatrix s.succ d (t,l) h =
      ∑ m, stitch (R.A s) (R.B s) (t (Fin.last s.val),l) (h (Fin.last s.val),m) *
        R.privateMatrix s.castSucc d (Path.drop t,m) (Path.drop h) := by
  simp only [privateMatrix,Matrix.of_apply]
  rw [spool_succ]
  exact Spool.extend_entry _ _ _ _ _ _

end Recording

end QuantumSwitch.Accuracy.Optimal.Precision
