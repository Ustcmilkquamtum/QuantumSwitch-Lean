import Accuracy.Optimal.Precision.RouteTilt

/-!
# A weighted off-diagonal pullback on a fixed history

The form on the successor memory need not be the identity. It is
unchanged by a successful primary branch. For the selected tag this
leaves both filters inside the raw off-diagonal transfer.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments Shared Gaussian
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 32768

def picks (a : Option (Tag K)) (j : Tag K) : Bool := decide (a = some j)

def rawMove (G : Geometry k) (c e : Bit) (D : CMatrix (Pair k)) : CMatrix (Raw k) :=
  Matrix.fromBlocks (G.Rᴴ * move c e D * G.R) 0 0 0

theorem rawMove_zero (G : Geometry k) (c e : Bit) : rawMove G c e 0 = 0 := by
  have hz : move c e (0 : CMatrix (Pair k)) = 0 := by ext; simp [move]
  rw [rawMove,hz,Matrix.mul_zero,Matrix.zero_mul]
  ext (i|i) (j|j) <;> rfl

theorem rawMove_scale (G : Geometry k) (c e : Bit) (D : CMatrix (Pair k)) (a : ℂ) :
    rawMove G c e (a • D) = a • rawMove G c e D := by
  rw [rawMove,move_scale,Matrix.mul_smul,Matrix.smul_mul]
  ext (i|i) (j|j) <;> simp [rawMove]

def Masked {M : Type} (G : Geometry k) (c e : Bit) (A : CMatrix (Raw k × M)) : Prop :=
  ∀ m n, ∃ D : CMatrix (Pair k), ∀ r s, A (r,m) (s,n) = rawMove G c e D r s

theorem masked_kronecker {M : Type} (G : Geometry k) (c e : Bit)
    (D : CMatrix (Pair k)) (A : CMatrix M) :
    Masked G c e (rawMove G c e D ⊗ₖ A) := by
  intro m n
  refine ⟨A m n • D,fun r s => ?_⟩
  rw [rawMove_scale,Matrix.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem cross_filter (G : Geometry k) (C : Fin K → CMatrix (Pair k)) (a : Tag K)
    (δ : ℂ) (c e : Bit) (D : CMatrix (Pair k)) :
    Iso.back (keepRaw (testA G C a δ)) (move c e D) =
      rawMove G c e ((conj δ * δ) • ((C (angle a c))ᴴ * D * C (angle a e))) := by
  rw [keepRaw_back,rawMove,move_scale,Matrix.mul_smul,Matrix.smul_mul,Iso.back,testA_pair]

namespace Setting

variable [NeZero k] [NeZero K] {q R : ℕ} (S : Setting k K q R)
  (D : Bank k K) (h : D.charge R q q)

theorem cross_A (a : Option (Tag K)) (u : Axes k) (i j : Data k)
    (V : BankValue k K R) :
    Masked S.G i.1 j.1 ((S.routeA D h (picks a)).pull (u.unitOp i j) V) := by
  rw [pull_A,crossEffect_none]
  simp only [zero_smul, Finset.sum_const_zero,add_zero,zero_add,testEffect,shutter_cross]
  cases a with
  | none =>
    simp only [picks,reduceCtorEq,decide_false,Bool.false_eq_true,ite_false,Iso.back,
      Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_kronecker,Finset.sum_const_zero]
    exact fun _ _ => ⟨0,by rw [rawMove_zero]; exact fun _ _ => rfl⟩
  | some a =>
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [ite_eq_left (show picks (some a) a = true by simp [picks]),matrix,
        Plan.success_primary,cross_filter]
      exact masked_kronecker _ _ _ _ _
    · intro b _ hb
      simp [picks,Ne.symm hb,Iso.back]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
