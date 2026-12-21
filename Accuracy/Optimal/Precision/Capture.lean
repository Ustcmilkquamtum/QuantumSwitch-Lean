import Accuracy.Optimal.Precision.BAForm
import Accuracy.Optimal.Precision.BLocal
import Accuracy.Optimal.Precision.Storage

/-!
# The output and all its frame derivatives after private isometries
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

open World Film Target

variable {X : Type} [Fintype X] {n : ℕ}

structure Capture (C : Circuit k K n) (X : Type) [Fintype X] where
  W : Matrix X (Trace C) ℂ
  iso : Wᴴ * W = 1

namespace Capture

variable {C : Circuit k K n} (S : Capture C X)

abbrev Hidden (k : ℕ) (X : Type) := X × Fin k

def close {Z : Type} (f : Trace C × (Z × Fin k) → ℂ) (u : Z × Hidden k X) :=
  ∑ e, S.W u.2.1 e * f (e,u.1,u.2.2)

def emit (t : Trial K) : Operators C →ₗ[ℂ] (WireOut k K × Hidden k X → ℂ) where
  toFun A := S.close fun e => runVec A (input k t) e.1 e.2
  map_add' A B := by
    funext u
    simp only [close,runVec,Pi.add_apply,Matrix.add_kronecker,Matrix.add_mulVec,
      mul_add,Finset.sum_add_distrib]
  map_smul' z A := by
    funext u
    simp only [close,runVec,Pi.smul_apply,Matrix.smul_kronecker,Matrix.smul_mulVec,
      RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _

variable [NeZero k]

theorem emit_motion {l : Label K} {c d : Bit} {p : Pair k}
    {L M N : World k K → Operators C}
    (h : ∀ e y z, Motion l c d p (fun w => L w e y z)
      (fun w => M w e y z) (fun w => N w e y z))
    (t : Trial K) (u : WireOut k K × Hidden k X) :
    Motion l c d p (fun w => S.emit t (L w) u)
      (fun w => S.emit t (M w) u) (fun w => S.emit t (N w) u) :=
  Motion.sum _ fun e _ => (Motion.sum _ fun r _ =>
    ((h e u.1 r.1).mul_const ((1 : CMatrix (Fin k)) u.2.2 r.2)).mul_const
      (input k t r)).const_mul (S.W u.2.1 e)

variable [NeZero K] (G : Geometry k) (O : Angles k K) (t : Trial K)

def output : Output k K (Hidden k X) :=
  ⟨fun w => S.emit t (source C G O (frames w)), continuous_pi fun u =>
    (S.emit_motion (L := fun w => source C G O (frames w))
      (M := fun w => sweep C (U K) G O (frames w) 0 1 (0,0))
      (N := fun w => sweep C (U K) G O (frames w) 1 0 (0,0))
      (motion_source C (U K) G O 0 1 (0,0)) t u).value⟩

def pulse (l : Label K) (c d : Bit) (p : Pair k) : Output k K (Hidden k X) :=
  ⟨fun w => S.emit t (sweep C l G O (frames w) c d p),continuous_pi fun u =>
    (S.emit_motion (L := fun w => source C G O (frames w))
      (M := fun w => sweep C l G O (frames w) c d p)
      (N := fun w => sweep C l G O (frames w) d c p.swap)
      (motion_source C l G O c d p) t u).forward⟩

def wave : Wave k K (Hidden k X) where
  field := S.output G O t
  pulse := S.pulse G O t
  law l c d p u :=
    S.emit_motion (L := fun w => source C G O (frames w))
      (M := fun w => sweep C l G O (frames w) c d p)
      (N := fun w => sweep C l G O (frames w) d c p.swap)
      (motion_source C l G O c d p) t u

end Capture

end QuantumSwitch.Accuracy.Optimal.Precision
