import Accuracy.Optimal.Moments.Arrays
import Accuracy.Optimal.Moments.Bracket

/-! # Matched directions of the record and frame actions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

theorem unit_mul {T : Type} [Fintype T] [DecidableEq T] (a b c d : T) :
    Matrix.single a b (1:ℂ) * Matrix.single c d 1 = if b = c then Matrix.single a d 1 else 0 := by
  by_cases h : b = c
  · subst c; simp
  ext
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and,h]

theorem WordAct.unit_lie (R : WordAct (Data k) H) (a b c d : Data k) :
    R.unit a b * R.unit c d - R.unit c d * R.unit a b =
      (if b = c then R.unit a d else 0) - (if d = a then R.unit c b else 0) := by
  simp only [unit,lie,unit_mul,map_sub,apply_ite R.gen,map_zero]

namespace Couple
variable (C : Couple k H)

def paired (c e : Bit) : CMatrix H :=
  ∑ i, ∑ j, (C.side false).unit (c,i) (e,j) * (C.side true).unit (c,i) (e,j)

theorem paired_side (s : Bool) (c e : Bit) :
    C.paired c e = ∑ i, ∑ j, (C.side s).unit (c,i) (e,j) * (C.side (!s)).unit (c,i) (e,j) := by
  cases s
  · rfl
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (C.independent false (c,i) (e,j) (c,i) (e,j)).eq

theorem paired_adj (c e : Bit) : (C.paired c e)ᴴ = C.paired e c := by
  rw [C.paired_side false c e,C.paired_side true e c]
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,WordAct.unit_adj]
  rw [Finset.sum_comm]
  rfl

def balanced (c e : Bit) (z : ℂ) : CMatrix H :=
  z • C.paired c e + conj z • C.paired e c

theorem balanced_adj (c e : Bit) (z : ℂ) : (C.balanced c e z)ᴴ = C.balanced c e z := by
  simp only [balanced,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,paired_adj,
    starRingEnd_apply,star_star,add_comm]

theorem single_comm (s : Bool) (u v i j : Data k) :
    let R := C.side s
    let S := C.side (!s)
    R.unit u v * S.unit u v * R.unit i j - R.unit i j * (R.unit u v * S.unit u v) =
      (if v = i then S.unit u v * R.unit u j else 0) -
        (if j = u then R.unit i v * S.unit u v else 0) := by
  dsimp only
  rw [mul_assoc,← (C.independent s i j u v).eq,← mul_assoc,← mul_assoc,← sub_mul,
    WordAct.unit_lie,sub_mul,ite_mul,ite_mul,zero_mul,(C.independent s u j u v).eq]

theorem paired_comm (s : Bool) (c e a b : Bit) (r t : Fin k) :
    let R := C.side s
    let S := C.side (!s)
    C.paired c e * R.unit (a,r) (b,t) - R.unit (a,r) (b,t) * C.paired c e =
      (if e = a then ∑ i, S.unit (c,i) (e,r) * R.unit (c,i) (b,t) else 0) -
      (if b = c then ∑ j, R.unit (a,r) (e,j) * S.unit (c,t) (e,j) else 0) := by
  dsimp only
  rw [C.paired_side s]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,C.single_comm]
  simp only [Finset.sum_sub_distrib,Prod.mk.injEq,ite_and,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end Couple

end QuantumSwitch.Accuracy.Optimal.Moments
