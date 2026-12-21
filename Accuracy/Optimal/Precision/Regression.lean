import Accuracy.Optimal.Precision.Pipe

/-!
# The two private adjoint updates at a cut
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
open Moments Pipe

namespace Recording

variable {q : ℕ} (R : Recording k K q)

abbrev Probes (k n : ℕ) := Path (CMatrix (Release k)) n

def inspect (t : Fin (q+1)) (U : Probes k t.val) (V : CMatrix (R.live t))
    (h g : History k K t.val) : CMatrix (R.live 0) :=
  (R.sectionAt t h)ᴴ * (kernel U ⊗ₖ V) * R.sectionAt t g

def retractAt (s : Fin q) (u : CMatrix (Release k)) (V : CMatrix (R.live s.succ))
    (e f : PairEnv k K) : CMatrix (R.live s.castSucc) :=
  port (Iso.back (R.A s) (u ⊗ₖ port (Iso.back (R.B s) V) e.2 f.2)) e.1 f.1

theorem kernel_drop {n : ℕ} (U : Probes k (n+1)) {X : Type} (V : CMatrix X) :
    kernel U ⊗ₖ V =
      Iso.perm (kernel (Path.drop U) ⊗ₖ (U (Fin.last n) ⊗ₖ V))
        (Path.outgoing _ _ _) (Path.outgoing _ _ _) := by
  ext ⟨r,x⟩ ⟨t,y⟩
  change (∏ i, U i (r i) (t i)) * V x y =
    (∏ i : Fin n, U i.castSucc (r i.castSucc) (t i.castSucc)) *
      (U (Fin.last n) (r (Fin.last n)) (t (Fin.last n)) * V x y)
  rw [Fin.prod_univ_castSucc,mul_assoc]

theorem extend_back (s : Fin q) (e f : PairEnv k K) (U : Probes k s.succ.val)
    (V : CMatrix (R.live s.succ)) :
    (R.extendAt s e)ᴴ * (kernel U ⊗ₖ V) * R.extendAt s f =
      kernel (Path.drop U) ⊗ₖ R.retractAt s (U (Fin.last s.val)) V e f := by
  erw [kernel_drop (n := s.val) U V,extendAt,extendAt]
  have ha {X Y D E : Type} (A : Matrix X Y ℂ) (i : D ≃ X) (j : E ≃ Y) :
      (Iso.perm A i j)ᴴ = Iso.perm Aᴴ j i := rfl
  rw [ha,Iso.perm_mul,Iso.perm_mul,layered,stitch_back,retractAt]
  rfl

theorem inspect_succ (s : Fin q) (U : Probes k s.succ.val) (V : CMatrix (R.live s.succ))
    (h g : History k K (s.val+1)) :
    R.inspect s.succ U V h g =
      R.inspect s.castSucc (Path.drop U)
        (R.retractAt s (U (Fin.last s.val)) V (h (Fin.last s.val)) (g (Fin.last s.val)))
        (Path.drop h) (Path.drop g) := by
  erw [inspect,section_succ,section_succ,pull_pair,extend_back]
  rfl

theorem inspect_zero (U : Probes k 0) (V : CMatrix (R.live 0)) (h g : History k K 0) :
    R.inspect 0 U V h g = V := by
  let i := eraseEmpty (R.live 0) (Release k)
  have he (x : History k K 0) :
      R.sectionAt 0 x = Iso.perm (1 : CMatrix (R.live 0)) i (Equiv.refl _) := rfl
  have hu : kernel U ⊗ₖ V = Iso.perm V i i := by
    ext ⟨r,m⟩ ⟨t,n⟩
    simp [kernel,Iso.perm,i,eraseEmpty]
  erw [inspect,he,hu]
  change Iso.back (Iso.perm (1 : CMatrix (R.live 0)) i (Equiv.refl _)) (Iso.perm V i i) = _
  rw [Iso.back_perm, Iso.back,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  rfl

end Recording

end QuantumSwitch.Accuracy.Optimal.Precision
