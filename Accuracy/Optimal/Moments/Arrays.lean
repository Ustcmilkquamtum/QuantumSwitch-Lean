import Accuracy.Optimal.Moments.Tiles

/-! # Generator matrices and columns with spectator multiplicity -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

namespace WordAct

variable (R : WordAct (Data k) H)

def tower (X : Register) (a b : Bit) (r : Bool) : Op H (more k X) (more k X) :=
  Matrix.of fun x y =>
    liftOp X (R.unit (a,turn r x.1.1 y.1.1) (b,turn r y.1.1 x.1.1)) (x.1.2,x.2) (y.1.2,y.2)

def column (X : Register) (a b : Bit) : Op H (twice k X) X :=
  Matrix.of fun x y => liftOp X (R.unit (a,x.1.1) (b,x.1.2.1)) (x.1.2.2,x.2) y

theorem tile_tower (X : Register) (a b : Bit) (r : Bool) (i j : Fin k) :
    tile (R.tower X a b r) i j =
      liftOp X (R.unit (a,turn r i j) (b,turn r j i)) := rfl

theorem lane_column (X : Register) (a b : Bit) (i j : Fin k) :
    lane (lane (R.column X a b) i) j = liftOp X (R.unit (a,i) (b,j)) := rfl

theorem tower_adj (X : Register) (a b : Bit) (r : Bool) :
    (R.tower X a b r)ᴴ = R.tower X b a r := by
  refine tile_ext fun i j => ?_
  change (tile (R.tower X a b r) j i)ᴴ = _
  rw [tile_tower,lift_adj,unit_adj,tile_tower]

end WordAct

structure Couple (k : ℕ) (H : Type) [Fintype H] [DecidableEq H] where
  side : Bool → WordAct (Data k) H
  split : ∀ (s : Bool) (G : CMatrix (Data k)) (i j : Data k),
    Commute ((side s).act G) ((side (!s)).unit i j)
  independent : ∀ (s : Bool) (u v i j : Data k),
    Commute ((side s).unit u v) ((side (!s)).unit i j)

def price (k : ℕ) (ℓ : ℝ) (a b : Bit) := k * den ℓ a b

theorem price_symm (k : ℕ) (ℓ : ℝ) (a b : Bit) : price k ℓ a b = price k ℓ b a := by
  simp [price,den,eq_comm]

theorem price_nonneg (k : ℕ) (hl : 0 < ℓ) (a b : Bit) : 0 ≤ price k ℓ a b :=
  mul_nonneg (Nat.cast_nonneg _) (den_pos hl _ _).le

namespace Couple

variable (C : Couple k H)

inductive Array (C : Couple k H) (ℓ : ℝ) : ∀ {X Y : Register}, ℝ → Op H Y X → Prop
  | grid (X : Register) (s : Bool) (c e : Bit) (r : Bool) :
    Array C ℓ (price k ℓ c e) ((C.side s).tower X c e r)
  | col (X : Register) (c e : Bit) :
    Array C ℓ (price k ℓ c e) ((C.side false).column X c e)
  | row (X : Register) (c e : Bit) :
    Array C ℓ (price k ℓ c e) ((C.side false).column X c e)ᴴ

def alphabet (hl : 1 ≤ ℓ) : Alphabet H where
  atom := C.Array ℓ
  pos := by
    intro X Y a T h
    cases h <;> apply price_nonneg _ (by linarith)
  adj := by
    intro X Y a T h
    cases h with
    | grid _ s c e r =>
      rw [WordAct.tower_adj,price_symm k ℓ c e]
      exact Array.grid _ _ _ _ _
    | col => exact Array.row _ _ _
    | row => rw [Matrix.conjTranspose_conjTranspose]; exact Array.col _ _ _

end Couple

end QuantumSwitch.Accuracy.Optimal.Moments
