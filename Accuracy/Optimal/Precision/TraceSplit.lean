import Accuracy.Optimal.Precision.RawExpansion

/-!
# The paired trajectory in the ordinary Kraus expansion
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

def flatten {D : Type} (p : Path (D × D) q) : Fin (2*q) → D :=
  fun i => if i.val % 2 = 0 then (p ⟨i.val / 2, by omega⟩).1 else (p ⟨i.val / 2, by omega⟩).2

@[simp] theorem flatten_A {D : Type} (p : Path (D × D) q) (s : Fin q) :
    flatten p (timeA s) = (p s).1 := by
  simp [flatten,timeA]

@[simp] theorem flatten_B {D : Type} (p : Path (D × D) q) (s : Fin q) :
    flatten p (timeB s) = (p s).2 := by
  have a : (timeB s).val % 2 ≠ 0 := by simp [timeB]
  have b : (timeB s).val / 2 = s.val := by unfold timeB; dsimp; omega
  unfold flatten
  rw [ite_eq_right a]
  exact congrArg (fun t => (p t).2) (Fin.ext b)

def pairs (D : Type) (q : ℕ) : (Fin (2*q) → D) ≃ Path (D × D) q where
  toFun x s := (x (timeA s), x (timeB s))
  invFun := flatten
  left_inv x := by
    funext i
    unfold flatten
    split <;> apply congrArg x <;> apply Fin.ext <;> simp only [timeA,timeB] <;> omega
  right_inv p := by
    funext s
    exact Prod.ext (flatten_A p s) (flatten_B p s)

def cut {D : Type} (x : Path D q) (t : Fin (q+1)) : Path D t.val :=
  fun i => x ⟨i.val, by omega⟩

theorem cut_last {D : Type} (x : Path D q) : cut x (Fin.last q) = x := rfl

theorem cut_drop {D : Type} (x : Path D q) (s : Fin q) :
    Path.drop (cut x s.succ) = cut x s.castSucc := rfl

theorem cut_new {D : Type} (x : Path D q) (s : Fin q) :
    cut x s.succ (Fin.last s.val) = x s := rfl

namespace Deck

variable (P : Deck (Device k K) X Y E q)

theorem ray_partial (D : Fin (2*q) → Box k K) (p : Fin (2*q) → Env k K)
    (v : X → ℂ) (t : Fin (q+1)) :
    P.ray (fun s => D (timeA s)) (fun s => D (timeB s))
        (P.first *ᵥ v) t (cut (pairs _ q p) t) =
      P.partialAmp (fun j => D j (p j)) t *ᵥ v := by
  induction t using Fin.induction with
  | zero => rfl
  | succ s ih =>
    rw [ray_succ,cut_drop,cut_new,ih,partialAmp_succ,Matrix.mulVec_mulVec]
    rfl

theorem ray_amp (D : Fin (2*q) → Box k K) (p : Fin (2*q) → Env k K)
    (v : X → ℂ) (e : E) :
    P.last e *ᵥ P.ray (fun s => D (timeA s)) (fun s => D (timeB s))
        (P.first *ᵥ v) (Fin.last q) (pairs _ q p) =
      P.amp (fun j => D j (p j)) e *ᵥ v := by
  rw [← cut_last (pairs _ q p),ray_partial,Matrix.mulVec_mulVec]
  rfl

end Deck

end QuantumSwitch.Accuracy.Optimal.Precision
