import Accuracy.Optimal.Moments.Bracket

/-! # Mixed products including powers of the interference operator -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

inductive Mixed (A : Alphabet H) (P : CMatrix H) (D : ℝ) :
    ∀ {Y X : Register}, ℕ → ℝ → Op H Y X → Prop
  | id (X : Register) : Mixed A P D (X := X) (Y := X) 0 1 1
  | power {Y X : Register} {n a} {T : Op H Y X} (h : Mixed A P D n a T) :
      Mixed A P D (n+1) a (T * liftOp X P)
  | letter {Y X Z : Register} {n a b} {T : Op H Y X} {R : Op H X Z}
      (h : Mixed A P D n a T) (g : Product A 1 b R) :
      Mixed A P D (n+1) (a*(4*D*b)) (T*R)
  | add {Y X : Register} {n a b} {T R : Op H Y X}
      (h : Mixed A P D n a T) (g : Mixed A P D n b R) :
      Mixed A P D n (a+b) (T+R)
  | pay {Y X : Register} {n a b} {T : Op H Y X}
      (h : Mixed A P D n a T) (he : a ≤ b) : Mixed A P D n b T

namespace Mixed
variable {D : ℝ} {A : Alphabet H} {T : Op H Y X} {R : Op H Z Y} {P : CMatrix H}

theorem nn (h : Mixed A P D n a T) (hd : 0 ≤ D) : 0 ≤ a := by
  induction h with
  | id => norm_num
  | power _ ih => exact ih
  | letter _ hR ih => exact mul_nonneg ih (mul_nonneg (by positivity) hR.pos)
  | add _ _ ih ig => exact add_nonneg ih ig
  | pay _ he ih => exact ih.trans he

theorem of_product (h : Product A 1 a T) : Mixed A P D 1 (4*D*a) T := by
  simpa only [Matrix.one_mul,one_mul] using (id (A := A) (P := P) (D := D) Y).letter h

theorem generator (X : Register) : Mixed A P D (Y := X) (X := X) 1 1 (liftOp X P) := by
  simpa only [Matrix.one_mul] using (id (A := A) (P := P) (D := D) X).power

theorem mul (g : Mixed A P D m b R) (h : Mixed A P D n a T) (hd : 0 ≤ D) :
    Mixed A P D (m+n) (b*a) (R*T) := by
  induction h with
  | id => simpa using g
  | power _ ih =>
    rw [← Matrix.mul_assoc,← Nat.add_assoc]
    exact ih.power
  | letter _ hR ih =>
    rw [← Matrix.mul_assoc,← Nat.add_assoc,← mul_assoc]
    exact ih.letter hR
  | add _ _ ih ig =>
    rw [Matrix.mul_add,mul_add]
    exact ih.add ig
  | pay _ he ih => exact ih.pay (mul_le_mul_of_nonneg_left he (g.nn hd))

theorem adj (h : Mixed A P D n a T) (hd : 0 ≤ D) (hp : Pᴴ = P) :
    Mixed A P D n a Tᴴ := by
  induction h with
  | id => rw [Matrix.conjTranspose_one]; exact id _
  | @power X n a T _ ih =>
    rw [Matrix.conjTranspose_mul,lift_adj,hp,Nat.add_comm n,← one_mul a]
    exact (generator _).mul ih hd
  | @letter X Z n a b T R _ hR ih =>
    rw [Matrix.conjTranspose_mul,Nat.add_comm n,mul_comm a]
    exact (of_product hR.adj).mul ih hd
  | add _ _ ih ig =>
    rw [Matrix.conjTranspose_add]
    exact ih.add ig
  | pay _ he ih => exact ih.pay he

theorem pow {T : Op H X X} (h : Mixed A P D 1 a T) (hd : 0 ≤ D) (j : ℕ) :
    Mixed A P D (X := X) (Y := X) j (a^j) (T^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact id _
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul h hd

end Mixed

end QuantumSwitch.Accuracy.Optimal.Moments
