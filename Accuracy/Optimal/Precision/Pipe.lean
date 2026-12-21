import Accuracy.Optimal.Precision.Timeline
import Accuracy.Optimal.Precision.MeanSignal

/-!
# Backward propagation of a product of probes

Each original environment index is held open on both legs. This gives a
matrix identity on the incoming live register, without any choice of a
simulator state or of a conditional probability distribution.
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
open Moments

namespace Pipe

variable {E X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def slice (A : Matrix Y (E × X) ℂ) (e : E) : Matrix Y X ℂ :=
  Matrix.of fun y x => A y (e,x)

def port (M : CMatrix (E × X)) (e f : E) : CMatrix X :=
  Matrix.of fun i j => M (e,i) (f,j)

omit [Fintype X] in
theorem at_port (A : Matrix Y (E × X) ℂ) (M : CMatrix Y) (e f : E) :
    (slice A e)ᴴ * M * slice A f = port (Iso.back A M) e f := by
  ext x y
  simp only [slice,port,Iso.back,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]

omit [Fintype Y] in
theorem layered {D : Type} [Fintype D] [DecidableEq D] (e f : E)
    (B : Matrix Z (E × Y) ℂ) (U : CMatrix D) (V : CMatrix Z) :
    ((1 : CMatrix D) ⊗ₖ slice B e)ᴴ * (U ⊗ₖ V) * ((1 : CMatrix D) ⊗ₖ slice B f) =
      U ⊗ₖ port (Iso.back B V) e f := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,at_port]

omit [Fintype X] in
theorem pull_pair (A B : Matrix Y X ℂ) (C D : Matrix Z Y ℂ) (U : CMatrix Z) :
    (C * A)ᴴ * U * (D * B) = Aᴴ * (Cᴴ * U * D) * B := by
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

variable {M N L : Register}

theorem slice_stitch (I : ADevice k K M N) (J : BDevice k K N L) (e : PairEnv k K) :
    slice (stitch I J) e = ((1 : CMatrix (Release k)) ⊗ₖ slice J e.2) * slice I e.1 := by
  ext ⟨r,l⟩ m
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [stitch,slice,Matrix.one_apply,ite_mul,Finset.sum_ite_irrel]

theorem stitch_back (I : ADevice k K M N) (J : BDevice k K N L) (e f : PairEnv k K)
    (U : CMatrix (Release k)) (V : CMatrix L) :
    port (Iso.back (stitch I J) (U ⊗ₖ V)) e f =
      port (Iso.back I (U ⊗ₖ port (Iso.back J V) e.2 f.2)) e.1 f.1 := by
  rw [← at_port,slice_stitch,slice_stitch,pull_pair,layered,at_port]

end Pipe

namespace Recording

variable {q : ℕ} (R : Recording k K q)

def sectionAt (t : Fin (q+1)) (h : History k K t.val) :
    Matrix (Tape k t.val × R.live t) (R.live 0) ℂ :=
  Pipe.slice (R.spool t) h

def extendAt (s : Fin q) (e : PairEnv k K) :
    Matrix (Tape k s.succ.val × R.live s.succ) (Tape k s.castSucc.val × R.live s.castSucc) ℂ :=
  Iso.perm ((1 : CMatrix (Tape k s.val)) ⊗ₖ Pipe.slice (stitch (R.A s) (R.B s)) e)
    (Path.outgoing _ _ _) (Equiv.refl _)

theorem section_succ (s : Fin q) (h : History k K (s.val+1)) :
    R.sectionAt s.succ h =
      R.extendAt s (h (Fin.last s.val)) * R.sectionAt s.castSucc (Path.drop h) := by
  ext ⟨r,l⟩ d
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  change R.privateMatrix s.succ d (r,l) h = _
  rw [privateMatrix_succ]
  change _ = ∑ t, ∑ m, ((1 : CMatrix (Tape k s.val)) (Path.drop r) t *
    stitch (R.A s) (R.B s) (r (Fin.last s.val),l) (h (Fin.last s.val),m)) *
    R.privateMatrix s.castSucc d (t,m) (Path.drop h)
  simp [Matrix.one_apply,ite_mul,Finset.sum_ite_irrel]

end Recording

end QuantumSwitch.Accuracy.Optimal.Precision
