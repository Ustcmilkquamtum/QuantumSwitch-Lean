import Accuracy.Optimal.Moments.WireCost
import Accuracy.Optimal.Moments.Transport

/-! # A change on one action fixes all arrays of the other -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

namespace Couple
variable (C : Couple k H) {G J : CMatrix (Data k)}

theorem unchanged (s : Bool) (h : G*J = 1) (i j : Data k) :
    (C.side s).act J * (C.side (!s)).unit i j * (C.side s).act G = (C.side (!s)).unit i j := by
  rw [(C.split s J i j).eq,mul_assoc,WordAct.mul,mul_eq_one_comm.mp h,WordAct.one,mul_one]

theorem idle_tower (s : Bool) (h : G*J = 1) (X : Register) (a b : Bit) (r : Bool) :
    moveThrough ((C.side s).act J) ((C.side s).act G) ((C.side (!s)).tower X a b r) =
      (C.side (!s)).tower X a b r := by
  apply tile_ext
  intro i j
  rw [moveThrough,tile_right,tile_left,WordAct.tile_tower,← lift_mul,← lift_mul,C.unchanged s h]

theorem idle_column (h : G*J = 1) (X : Register) (a b : Bit) :
    moveThrough ((C.side true).act J) ((C.side true).act G) ((C.side false).column X a b) =
      (C.side false).column X a b := by
  apply lane_ext
  intro i
  apply lane_ext
  intro j
  have he := C.unchanged true h (a,i) (b,j)
  rw [moveThrough,lane_mul,lane_mul,lane_left,lane_left,WordAct.lane_column,← lift_mul,
    ← lift_mul]
  exact congrArg (liftOp X) he

variable (hl : 1 ≤ ℓ)
theorem gridProduct (X : Register) (s : Bool) (a b : Bit) (r : Bool) :
    Product (C.alphabet hl) 1 (price k ℓ a b) ((C.side s).tower X a b r) :=
  Product.atom (Array.grid X s a b r)

theorem colProduct (X : Register) (a b : Bit) :
    Product (C.alphabet hl) 1 (price k ℓ a b) ((C.side false).column X a b) :=
  Product.atom (Array.col X a b)

end Couple

end QuantumSwitch.Accuracy.Optimal.Moments
