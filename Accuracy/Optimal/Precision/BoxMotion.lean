import Accuracy.Optimal.Precision.DarkMotion
import Accuracy.Optimal.Precision.LinkMotion

/-!
# Moving the public frames through one complete query

Both the retraction and the auxiliary reset label are retained on
every changed channel. In particular the derivative on the unused
input subspace is part of the same identity.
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

namespace World

variable [NeZero k] [NeZero K]
  (l : Label K) (G : Geometry k) (O : Angles k K) (F : Frames k K)
  (c d : Bit) (p : Pair k)

def dA : Box k K :=
  install (dCoreA l G O F c d p) (twist F.T) +
    install (coreA G O F.VA) (dTwist l c d p F)

def dB : Box k K :=
  install (dCoreB l F c d p) 1

def change (t : ℕ) : Box k K :=
  if t % 2 = 0 then dA l G O F c d p else dB l F c d p

theorem motion_A (e : Env k K) (y x : Port k K) :
    Motion l c d p (fun w => boxA G O (frames w) e y x)
      (fun w => dA l G O (frames w) c d p e y x)
      (fun w => dA l G O (frames w) d c p.swap e y x) := by
  have hm := Motion.sum Finset.univ fun u _ =>
    (Motion.sum Finset.univ fun v _ =>
      (coreA_motion l c d p e.2 y v G O).mul (twist_motion l c d p v u)).mul_const
        (retract e.1 u x)
  unfold boxA install
  simp only [Matrix.mul_apply]
  apply hm.congr
  all_goals intro w; simp only [dA,Pi.add_apply,install,Matrix.add_apply,Matrix.mul_apply,
    Finset.sum_add_distrib,add_mul]

theorem motion_B (e : Env k K) (y x : Port k K) :
    Motion l c d p (fun w => boxB (frames w) e y x)
      (fun w => dB l (frames w) c d p e y x)
      (fun w => dB l (frames w) d c p.swap e y x) := by
  simp only [boxB,dB,install,Matrix.mul_one,Matrix.mul_apply]
  exact Motion.sum _ fun u _ => (coreB_motion _ _ _ _ y u e.2).mul_const _

theorem motion_fills {n : ℕ} (t : Fin n) (e : Env k K) (y x : Port k K) :
    Motion l c d p (fun w => fills G O (frames w) t e y x)
      (fun w => change l G O (frames w) c d p t.val e y x)
      (fun w => change l G O (frames w) d c p.swap t.val e y x) := by
  by_cases ht : t.val % 2 = 0
  · simp only [fills,change,ite_eq_left ht]
    exact motion_A _ _ _ _ _ _ _ _ _
  · simp only [fills,change,ite_eq_right ht]
    exact motion_B _ _ _ _ _ _ _

end World

end QuantumSwitch.Accuracy.Optimal.Precision
