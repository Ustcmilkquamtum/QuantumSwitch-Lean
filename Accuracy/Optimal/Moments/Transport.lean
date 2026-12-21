import Accuracy.Optimal.Moments.Magnitude

/-! # Transport through bounded sums of array products -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {A : Alphabet H} {T : Op H Y X} {R : Op H Z Y} {G J : CMatrix H}

def moveThrough (J G : CMatrix H) (T : Op H Y X) : Op H Y X :=
  liftOp Y J * T * liftOp X G

structure Change (A : Alphabet H) (J G : CMatrix H) : Prop where
  right : G * J = 1
  one : ∀ {Z Y : Register} {b : ℝ} {R : Op H Z Y}, A.atom b R →
    Product A 1 (1024*b) (moveThrough J G R)

namespace Change

theorem left (h : Change A J G) : J * G = 1 := mul_eq_one_comm.mp h.right

theorem through (h : Change A J G) (R : Op H Z Y) (T : Op H Y X) :
    moveThrough J G (R*T) = moveThrough J G R * moveThrough J G T := by
  simp only [moveThrough,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (liftOp Y G),← lift_mul,h.right,lift_one,Matrix.one_mul]

theorem pass (h : Change A J G) (L : Matrix Y X ℂ) :
    moveThrough J G (X := X) (Y := Y) (spect H L) = spect H L := by
  rw [moveThrough,Matrix.mul_assoc,spect_move,← Matrix.mul_assoc,← lift_mul,h.left,lift_one,
    Matrix.one_mul]

theorem product (h : Change A J G) (hT : Product A p a T) :
    Product A p (1024^p*a) (moveThrough J G T) := by
  induction hT with
  | id =>
    rw [moveThrough,Matrix.mul_one,← lift_mul,h.left,lift_one,pow_zero,one_mul]
    exact Product.id _
  | out _ L hb hL ih =>
    rw [h.through,h.pass,mul_left_comm]
    exact ih.out L hb hL
  | push _ hR ih =>
    rw [h.through,show ∀ (p : ℕ) (b a : ℝ), (1024:ℝ)^(p+1)*(b*a) =
      (1024*b)*(1024^p*a) from fun p b a => by rw [pow_succ]; ring]
    apply (h.one hR).mul ih |>.extend
    omega
  | plus _ _ ih ig =>
    rw [moveThrough,Matrix.mul_add,Matrix.add_mul,mul_add]
    exact ih.plus ig
  | scale _ z ih =>
    rw [moveThrough,Matrix.mul_smul,Matrix.smul_mul,mul_left_comm]
    exact ih.scale z
  | enlarge _ he ih => exact ih.enlarge (mul_le_mul_of_nonneg_left he (by positivity))
  | pad hT ih =>
    apply ih.pad.enlarge
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by norm_num)) hT.pos

end Change

end QuantumSwitch.Accuracy.Optimal.Moments
