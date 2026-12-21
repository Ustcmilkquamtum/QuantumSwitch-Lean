import Accuracy.Optimal.Precision.Propagation
import Accuracy.Optimal.Precision.TapeGate

/-!
# A control value available from a fixed cut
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

open Moments Transcript

variable {q t : ℕ} {J : Type} {D : DoubleTape k K q}

/-- The value is constant along every future history edge. -/
structure Frozen (D : DoubleTape k K q) (t : ℕ) (J : Type) where
  live : ∀ i : Fin (q+1), D.live i → J
  mid : ∀ i : Fin q, D.mid i → J
  first : ∀ i, t ≤ atA i → ∀ r n f m,
    D.A i (r,n) (f,m) ≠ 0 → mid i n = live i.castSucc m
  second : ∀ i, t ≤ atB i → ∀ r n f m,
    D.B i (r,n) (f,m) ≠ 0 → live i.succ n = mid i m

namespace Frozen

def constant (D : DoubleTape k K q) (t : ℕ) (u : J) : Frozen D t J where
  live _ _ := u
  mid _ _ := u
  first _ _ _ _ _ _ _ := rfl
  second _ _ _ _ _ _ _ := rfl

def map {Y : Type} (T : Frozen D t J) (f : J → Y) : Frozen D t Y where
  live i := f ∘ T.live i
  mid i := f ∘ T.mid i
  first i h _ _ _ _ he := congrArg f (T.first i h _ _ _ _ he)
  second i h _ _ _ _ he := congrArg f (T.second i h _ _ _ _ he)

def atLeft (s : Fin q) (T : Frozen D (atA s) (CMatrix (Release k))) (Z : CMatrix (Fin k)) :
    Propagation D (atA s + 1) where
  live i m := focusA s (T.live i m) Z i i
  mid i m := focusA s (T.mid i m) Z i.succ i.castSucc
  first i h r n f m he := by
    simp only [T.first i (Nat.le_of_succ_le h) r n f m he]
    exact focusA_A s _ Z i i.castSucc (by intro h'; subst i; omega)
  second i h r n f m he := by
    simp only [T.second i (Nat.le_of_succ_le h) r n f m he]
    exact focusA_B s _ Z i.succ i

def atRight (s : Fin q) (T : Frozen D (atB s) (CMatrix (Release k))) (Z : CMatrix (Fin k)) :
    Propagation D (atB s + 1) where
  live i m := focusB s (T.live i m) Z i i
  mid i m := focusB s (T.mid i m) Z i.succ i.castSucc
  first i h r n f m he := by
    simp only [T.first i (Nat.le_of_succ_le h) r n f m he]
    exact focusB_A s _ Z i i.castSucc
  second i h r n f m he := by
    simp only [T.second i (Nat.le_of_succ_le h) r n f m he]
    exact focusB_B s _ Z i.succ i (by intro h'; subst i; omega)

end Frozen

end QuantumSwitch.Accuracy.Optimal.Precision
