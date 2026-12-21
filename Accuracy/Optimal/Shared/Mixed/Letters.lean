import Accuracy.Optimal.Shared.Mixed.Chart

/-! # Constants, defining representations and conjugate representations -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Mixed.Chart
open Lower Lower.Frame

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {n : ℕ} (P : Chart E n)

theorem eval_single (x : P.R) : P.eval (Pi.single x 1) = P.base x := by
  funext V
  simp [eval,Pi.single_apply,ite_mul]

def constant (n : ℕ) (z : ℂ) : Chart E n where
  R := Register.of Unit
  base _ _ := z
  gen _ _ := 0
  regular _ := Haar.Regular.const _
  deriv := by intro i j x V; simp
  adj := by intro i j; simp
  control := by
    intro I _ h t ht hp hr v
    rw [show stack h (fun _ _ => (0 : CMatrix Unit)) = 0 by
        ext; simp [stack],Matrix.zero_mulVec]
    simp only [weight,Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,Finset.sum_const_zero]
    positivity

def direct (x : E) : Chart E 1 where
  R := Register.of E
  base i V := V.val x i
  gen i j := Matrix.single i j 1
  regular _ := Haar.Regular.entry _ _
  deriv := by
    intro i j y V
    simp [Matrix.single_apply,ite_and,ite_mul]
  adj := by intro i j; simp
  control := by
    intro I _ h t ht hp hr
    have he : stack h (fun i j => Matrix.single i j 1) = block h := by
      ext
      simp [stack,block,Matrix.single_apply,ite_and,mul_ite]
    rw [he,Nat.cast_one,one_mul]
    exact hp

def dual (x : E) : Chart E 1 where
  R := Register.of E
  base i V := conj (V.val x i)
  gen i j := -Matrix.single j i 1
  regular i := (Haar.Regular.entry _ _).conj
  deriv := by
    intro i j y V
    simp [Matrix.single_apply,ite_and,ite_mul]
    split <;> simp
  adj := by intro i j; simp
  control := by
    intro I _ h t ht hp hr
    have he : stack h (fun i j => -Matrix.single j i 1) = -reverse h := by
      ext
      simp [stack,reverse,Matrix.single_apply,ite_and,mul_ite]
    rw [he,Nat.cast_one,one_mul]
    intro v
    rw [Matrix.neg_mulVec]
    simpa only [weight,Pi.neg_apply,norm_neg] using hr v

end QuantumSwitch.Accuracy.Optimal.Shared.Mixed.Chart
