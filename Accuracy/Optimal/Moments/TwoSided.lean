import Accuracy.Optimal.Moments.Update
import Accuracy.Optimal.Moments.Balance

/-! # Pairing an increment with its reverse -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

def both {Y X : Type} (z : ℂ) (T R : Matrix Y X ℂ) := z • T + conj z • R

theorem both_adj {I : Type} {M N : CMatrix I} (h : Mᴴ = N) (z : ℂ) :
    (both z M N)ᴴ = both z M N := by
  subst N
  simp only [both,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,starRingEnd_apply,
    star_star,Matrix.conjTranspose_conjTranspose,add_comm]

theorem both_left {I J K : Type} [Fintype J] (L : Matrix I J ℂ) (z : ℂ) (M N : Matrix J K ℂ) :
    L * both z M N = both z (L*M) (L*N) := by rw [both,Matrix.mul_add,Matrix.mul_smul,
      Matrix.mul_smul,both]

theorem both_right {I J K : Type} [Fintype J] (L : Matrix J K ℂ) (z : ℂ) (M N : Matrix I J ℂ) :
    both z M N * L = both z (M*L) (N*L) := by rw [both,Matrix.add_mul,Matrix.smul_mul,
      Matrix.smul_mul,both]

theorem both_comm {I : Type} [Fintype I] {A M N : CMatrix I} (h : Commute A M) (g : Commute A N)
    (z : ℂ) : Commute A (both z M N) := by
  unfold Commute SemiconjBy
  rw [both_left,both_right,h.eq,g.eq]

theorem Supported.both {I : Type} [Fintype I] {A M N : CMatrix I}
    (h : Supported A M) (g : Supported A N) (z : ℂ) : Supported A (Moments.both z M N) where
  left := by rw [both_left,h.left,g.left]
  right := by rw [both_right,h.right,g.right]

theorem Product.both {A : Alphabet H} {T R : Op H Y X}
    (ht : Product A n a T) (hr : Product A n a R) (z : ℂ) :
    Product A n (2*‖z‖*a) (Moments.both z T R) := by
  exact ((ht.scale z).plus (hr.scale (conj z))).enlarge
    (le_of_eq (by rw [Complex.norm_conj]; ring))

end QuantumSwitch.Accuracy.Optimal.Moments
