import Accuracy.Optimal.Precision.DisplayStep

/-!
# Peeling off one retained B record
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

variable {R n : ℕ}

namespace Epoch.Display

variable {E F : Epoch k K} (d : Display (Tape k n) E F)

def release : Display (Tape k (n+1)) E F.retain where
  rep := (Equiv.prodCongr (Path.snoc (Release k) n).symm (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) d.rep))
  bank y i := d.bank ((Path.snoc (Release k) n).symm y).2 i

theorem release_snoc (x : Tape k n) (u : Release k) (i : E.hist) :
    d.release.rep (Path.snoc _ n (u,x),i) = (u,d.rep (x,i)) := by
  have he (s : Tape k (n+1)) : d.release.rep (s,i) =
      (((Path.snoc _ n).symm s).1,d.rep (((Path.snoc _ n).symm s).2,i)) := rfl
  rw [he,Equiv.symm_apply_apply]

theorem release_state (x : Tape k n) (u : Release k) (v : E.state R) :
    F.expose (d.release.showState R (Path.snoc _ n (u,x),v)) = (u,d.showState R (x,v)) := by
  rcases v with ⟨i,m⟩
  have he (s : Tape k (n+1)) :
      F.expose (d.release.showState R (s,⟨i,m⟩)) =
        (((Path.snoc (Release k) n).symm s).1,
          d.showState R (((Path.snoc _ n).symm s).2,⟨i,m⟩)) := rfl
  rw [he,Equiv.symm_apply_apply]

variable {G : E.Flow R} {H : F.Flow R}

theorem close (h : d.Agrees G H) (r : Release k)
    (u : (E.advance G).state R) (v : E.state R) (e : Env k K) (y z : Tape k n) :
    F.close H ((d.advance h).release.showState R (Path.snoc _ n (r,y),u))
      (e,d.showState R (z,v)) =
        if y = z then E.step G (r,u) (e,v) else 0 := by
  rw [Epoch.close,Iso.perm,Matrix.of_apply,release_state,Equiv.refl_apply]
  exact d.step h r u v e y z

end Epoch.Display

end QuantumSwitch.Accuracy.Optimal.Precision
