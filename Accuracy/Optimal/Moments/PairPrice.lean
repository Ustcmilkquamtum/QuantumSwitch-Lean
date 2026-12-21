import Accuracy.Optimal.Moments.IdleSide

/-! # Accounting for a changed group on either index -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {A : Alphabet H} {T R : Op H Y X}

theorem Product.sub (ht : Product A p a T) (hr : Product A p b R) : Product A p (a+b) (T-R) :=
  sub_eq_add_neg T R ▸ ht.plus hr.neg

theorem Product.gate (ht : Product A p a T) (u : Prop) [Decidable u] :
    Product A p a (if u then T else 0) := by
  split
  · exact ht
  exact (Product.zero _ _ _).enlarge ht.pos

theorem price_cross (k : ℕ) (ℓ : ℝ) {c e : Bit} (h : c ≠ e) : price k ℓ c e = k*ℓ := by
  simp [price,den,h]

theorem den_range (hl : 1 ≤ ℓ) (a b : Bit) : ℓ ≤ den ℓ a b ∧ den ℓ a b ≤ ℓ^2 := by
  unfold den
  split <;> constructor <;> nlinarith

def shiftCost (k : ℕ) (ℓ : ℝ) (a b : Bit) := (k*ℓ^2)*price k ℓ a b

theorem shift_price (k : ℕ) (hl : 1 ≤ ℓ) {c e : Bit} (h : c ≠ e) (i j a b : Bit) :
    price k ℓ c e * price k ℓ i j ≤ shiftCost k ℓ a b := by
  have hp : 0 ≤ ℓ := by linarith
  rw [price_cross k ℓ h,shiftCost,price,price]
  have h₁ := (den_range hl i j).2
  have h₂ := (den_range hl a b).1
  calc
    _ ≤ (k*ℓ)*(k*ℓ^2) := by gcongr
    _ = (k*ℓ^2)*(k*ℓ) := mul_comm _ _
    _ ≤ _ := by gcongr

theorem shift_price' (k : ℕ) (hl : 1 ≤ ℓ) {c e : Bit} (h : c ≠ e) (i j a b : Bit) :
    price k ℓ i j * price k ℓ c e ≤ shiftCost k ℓ a b := by
  rw [mul_comm]
  exact shift_price k hl h i j a b

end QuantumSwitch.Accuracy.Optimal.Moments
