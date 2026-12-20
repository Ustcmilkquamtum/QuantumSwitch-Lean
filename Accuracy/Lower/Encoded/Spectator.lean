import Accuracy.Lower.Encoded.Conditional

/-!
# Carrying an untouched program through both singleton tests

The tensor identities apply separately to each outcome and all input
matrices. Preparing the programs before the tests gives exactly the
same action as decoding them only on the residual branch.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded.Tap

open Matrix QIT
open scoped Kronecker

variable {P : Probability} {k : ℕ} {X H : Type} [Fintype X] [DecidableEq X]
    [Fintype H] [DecidableEq H] (T : Tap P k X H)

def spectator (R : Type) : Tap P k (X × R) (H × R) where
  split := {
    toFun z := (( (T.split z.1).1,z.2),(T.split z.1).2)
    invFun z := (T.split.symm (z.1.1,z.2),z.1.2)
    left_inv z := by simp
    right_inv z := by simp }
  flip := Equiv.prodCongr T.flip (Equiv.refl R)
  amount x := T.amount x.1
  valid x := T.valid x.1

variable {R : Type} [Fintype R] [DecidableEq R]

omit [Fintype X] [DecidableEq X] [Fintype R] [Fintype H] in
theorem spectator_step (b : Bool) (M : CMatrix (Fin k)) :
    (T.spectator R).step b M = T.step b M ⊗ₖ (1 : CMatrix R) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  cases b <;> by_cases hi : i = j <;>
    simp [spectator,step,origin,route,hi,Matrix.kroneckerMap_apply]

omit [Fintype H] in
theorem spectator_branch (b : Bool) (A : Active k) (ρ : CMatrix X) (σ : CMatrix R) :
    (T.spectator R).branch A b (ρ ⊗ₖ σ) = T.branch A b ρ ⊗ₖ σ := by
  cases b <;>
    simp only [branch,MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,
      spectator_step,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one] <;>
    ext x y <;> simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded.Tap
