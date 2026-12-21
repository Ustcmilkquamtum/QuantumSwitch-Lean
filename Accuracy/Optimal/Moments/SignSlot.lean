import Accuracy.Optimal.Moments.Sign

/-! # The frame derivative and its physical one-site estimates survive the signs -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

namespace Parity
variable {k n q : ℕ} {X Y : Register} {A r : ℝ} {c e : Bit}
  (I : Finset (Fin q)) (s : Fin q)

def signed (S : Slot k X Y) : Slot k X Y := { S with pre := paint I s S.pre }

theorem isometric {S : Slot k X Y} (h : S.Isometric) : (signed I s S).Isometric :=
  ⟨(paint_gram I s _ _).trans h.1,h.2⟩

theorem eval (S : Slot k X Y) (V : Basis k) :
    (signed I s S).eval V = paint I s (S.eval V) := by
  classical
  ext y x
  simp only [Slot.eval,Slot.frame,signed,paint,Matrix.of_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem batch (S : Slot k X Y) (b : Bit) : (signed I s S).batch b = paint I s (S.batch b) := by
  classical
  ext v x
  simp only [Slot.batch,Slot.slice,signed,paint,Matrix.of_apply,mul_ite,mul_zero]
  rfl

theorem good {S : Slot k X Y} (h : S.Local A r) : (signed I s S).Local A r := by
  constructor
  · intro a
    rw [batch]
    exact paint_bound I s (h.fresh a)
  · rw [batch,batch]
    erw [paint_gram I s (S.batch 0) (S.batch 1)]
    exact h.metric
  intro a b x y
  have he := congrArg (fun z => conj (sign I s 0)*sign I s 1*z) (h.test a b x y)
  rw [mul_zero,Finset.mul_sum] at he
  refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) he
  simp only [signed,paint,Matrix.of_apply,phase,map_mul,mul_mul_mul_comm]


end Parity

end QuantumSwitch.Accuracy.Optimal.Moments
