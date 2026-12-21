import Accuracy.Optimal.Moments.PairColumn
import Accuracy.Optimal.Moments.PairPrice

/-! # Each commutator adds one array and costs one dimension divisor -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

namespace Couple
variable (C : Couple k H) (hl : 1 ≤ ℓ) {c e : Bit} (h : c ≠ e)

include h in
theorem grid_charge (X : Register) (s : Bool) (a b : Bit) (r : Bool) :
    Product (C.alphabet hl) 2 (2 * shiftCost k ℓ a b)
      (bracket (C.paired c e) ((C.side s).tower X a b r)) := by
  rw [two_mul]
  cases r
  · rw [C.grid_first]
    exact (((C.gridProduct hl X (!s) c e true).mul
      (C.gridProduct hl X s c b false)).enlarge (shift_price k hl h c b a b)).gate _ |>.sub
        ((((C.gridProduct hl X s a e false).mul
          (C.gridProduct hl X (!s) c e true)).enlarge (shift_price' k hl h a e a b)).gate _)
  rw [C.grid_second]
  exact (((C.gridProduct hl X s c b true).mul
    (C.gridProduct hl X (!s) c e false)).enlarge (shift_price' k hl h c b a b)).gate _ |>.sub
      ((((C.gridProduct hl X (!s) c e false).mul
        (C.gridProduct hl X s a e true)).enlarge (shift_price k hl h a e a b)).gate _)

include h in
theorem column_charge (X : Register) (a b : Bit) :
    Product (C.alphabet hl) 2 (2 * shiftCost k ℓ a b)
      (bracket (C.paired c e) ((C.side false).column X a b)) := by
  rw [two_mul,C.column_comm]
  have hs := Product.switch_bound (A := C.alphabet hl) k X
  apply Product.sub
  · exact (((C.gridProduct hl (more k X) true c e true).mul
      (C.colProduct hl X c b)).enlarge (shift_price k hl h c b a b)).gate _
  have ht := hs.mul ((C.gridProduct hl (more k X) true c e false).mul
    (hs.mul (C.colProduct hl X a e)))
  rw [one_mul,one_mul] at ht
  exact (ht.enlarge (shift_price k hl h a e a b)).gate _

include h in
theorem charge {R : Op H Y X} (ha : C.Array ℓ a R) :
    Product (C.alphabet hl) 2 (2 * (k*ℓ^2*a)) (bracket (C.paired c e) R) := by
  cases ha with
  | grid W s a b r => exact C.grid_charge hl h W s a b r
  | col _ a b => exact C.column_charge hl h X a b
  | row _ a b =>
    have hs := (C.column_charge hl (Ne.symm h) Y a b).adj.neg
    rw [bracket_adjoint,neg_neg,C.paired_adj] at hs
    exact hs

end Couple

end QuantumSwitch.Accuracy.Optimal.Moments
