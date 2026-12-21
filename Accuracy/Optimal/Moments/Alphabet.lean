import Accuracy.Optimal.Moments.Action

/-! # Products with bounded changes of the spectator register -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

abbrev Op (H : Type) (Y X : Register) := Matrix (Y × H) (X × H) ℂ

def spect (H : Type) [DecidableEq H] {X Y : Type} (L : Matrix Y X ℂ) :=
  L ⊗ₖ (1 : CMatrix H)

def liftOp (X : Register) (A : CMatrix H) := (1 : CMatrix X) ⊗ₖ A

omit [Fintype H] in
@[simp] theorem spect_one : spect H (1 : CMatrix X) = 1 := Matrix.one_kronecker_one
omit [Fintype H] in
@[simp] theorem lift_one : liftOp X (1 : CMatrix H) = 1 := Matrix.one_kronecker_one

omit [Fintype H] in
@[simp] theorem spect_adj (L : Matrix Y X ℂ) : (spect H L)ᴴ = spect H Lᴴ := by
  rw [spect,spect,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
omit [Fintype H] [DecidableEq H] in
@[simp] theorem lift_adj (A : CMatrix H) : (liftOp X A)ᴴ = liftOp X Aᴴ := by
  rw [liftOp,liftOp,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

theorem spect_mul (H : Type) [Fintype H] [DecidableEq H] (M : Matrix Z Y ℂ) (L : Matrix Y X ℂ) :
    spect H (M*L) = spect H M * spect H L := by
  rw [spect,spect,spect,← Matrix.mul_kronecker_mul,one_mul]

omit [DecidableEq H] in
theorem lift_mul (X : Register) (A B : CMatrix H) :
    liftOp X (A*B) = liftOp X A * liftOp X B := by
  rw [liftOp,liftOp,liftOp,← Matrix.mul_kronecker_mul,one_mul]

theorem spect_move (L : Matrix Y X ℂ) (A : CMatrix H) :
    spect H L * liftOp X A = liftOp Y A * spect H L := by
  rw [spect,liftOp,liftOp,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one]

theorem spect_move_pow (L : Matrix Y X ℂ) (A : CMatrix H) (p : ℕ) :
    spect H L * (liftOp X A)^p = (liftOp Y A)^p * spect H L := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ,pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,spect_move,
      ← Matrix.mul_assoc]

structure Alphabet (H : Type) [Fintype H] [DecidableEq H] where
  atom : ∀ {X Y : Register}, ℝ → Op H Y X → Prop
  pos : ∀ {X Y : Register} {a : ℝ} {T : Op H Y X}, atom a T → 0 ≤ a
  adj : ∀ {X Y : Register} {a : ℝ} {T : Op H Y X}, atom a T → atom a Tᴴ

/-- At most p letters. The budget is additive over sums and multiplicative
under composition. It includes the size of spectator operations. -/
inductive Product (A : Alphabet H) : ∀ {X Y : Register}, ℕ → ℝ → Op H Y X → Prop
  | id (X : Register) : Product A (X := X) (Y := X) 0 1 1
  | out {X Y Z : Register} {p a b} {T : Op H Y X} (h : Product A p a T)
      (L : Matrix Z Y ℂ) (hb : 0 ≤ b) (hL : Bound (b^2) L) :
      Product A (Y := Z) p (b*a) (spect H L * T)
  | push {X Y Z : Register} {p a b} {T : Op H Y X} {R : Op H Z Y} (h : Product A p a T)
      (hR : A.atom b R) : Product A (p+1) (b*a) (R*T)
  | plus {X Y : Register} {p a b} {T R : Op H Y X} (h : Product A p a T)
      (g : Product A p b R) : Product A p (a+b) (T+R)
  | scale {X Y : Register} {p a} {T : Op H Y X} (h : Product A p a T) (z : ℂ) :
      Product A p (‖z‖*a) (z • T)
  | enlarge {X Y : Register} {p a b} {T : Op H Y X} (h : Product A p a T) (hb : a ≤ b) :
      Product A p b T
  | pad {X Y : Register} {p a} {T : Op H Y X} (h : Product A p a T) :
      Product A (p+1) a T

namespace Product

variable {A : Alphabet H} {T : Op H Y X} {R : Op H Z Y}

theorem pos (h : Product A p a T) : 0 ≤ a := by
  induction h with
  | push _ g ih => exact mul_nonneg (A.pos g) ih
  | enlarge _ g ih => exact ih.trans g
  | _ => positivity

theorem atom (h : A.atom a T) : Product A 1 a T := by
  simpa only [mul_one, Matrix.mul_one] using (id (A := A) X).push h

theorem single (L : Matrix Y X ℂ) (ha : 0 ≤ a) (hb : Bound (a^2) L) :
    Product A (X := X) (Y := Y) 0 a (spect H L) := by
  simpa only [mul_one, Matrix.mul_one] using (id (A := A) X).out (Z := Y) L ha hb

theorem extend (h : Product A p a T) (hm : p ≤ m) : Product A m a T := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.pad

theorem mul (g : Product A m b R) (h : Product A p a T) :
    Product A (m+p) (b*a) (R*T) := by
  induction g generalizing X with
  | id => simpa using h
  | out _ L hb hL ih =>
    rw [Matrix.mul_assoc,mul_assoc]
    exact (ih h).out L hb hL
  | push _ hR ih =>
    rw [Matrix.mul_assoc,mul_assoc,Nat.succ_add]
    exact (ih h).push hR
  | plus _ _ ih ig =>
    rw [Matrix.add_mul,add_mul]
    exact (ih h).plus (ig h)
  | scale _ z ih =>
    rw [Matrix.smul_mul,mul_assoc]
    exact (ih h).scale z
  | enlarge _ he ih => exact (ih h).enlarge (mul_le_mul_of_nonneg_right he h.pos)
  | pad _ ih => rw [Nat.succ_add]; exact (ih h).pad

theorem adj (h : Product A p a T) : Product A p a Tᴴ := by
  induction h with
  | id => rw [Matrix.conjTranspose_one]; exact id _
  | out _ L hb hL ih =>
    rw [Matrix.conjTranspose_mul,spect_adj,mul_comm]
    exact ih.mul (single _ hb (hL.adjoint (sq_nonneg _)))
  | push _ hR ih =>
    rw [Matrix.conjTranspose_mul,mul_comm]
    exact ih.mul (atom (A.adj hR))
  | plus _ _ ih ig =>
    rw [Matrix.conjTranspose_add]
    exact ih.plus ig
  | scale _ z ih =>
    rw [Matrix.conjTranspose_smul]
    simpa only [norm_star] using ih.scale (star z)
  | enlarge _ he ih => exact ih.enlarge he
  | pad _ ih => exact ih.pad

end Product

end QuantumSwitch.Accuracy.Optimal.Moments
