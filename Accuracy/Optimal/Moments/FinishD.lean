import Accuracy.Optimal.Moments.Finish

/-! # Product rule on the new visible answer -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

namespace Slot
variable (S : Slot k X Y)

theorem deliver_deriv (i j : Data k) (y : Y) (w : S.Wire) :
    Haar.HasD i j (fun V => S.deliver V y w)
      (fun V => (S.deliver V * S.d i j) y w)
      (fun V => (S.deliver V * S.d j i) y w) := by
  simp only [deliver,Matrix.mul_assoc]
  simpa only [Matrix.mul_apply] using
    Haar.HasD.sum Finset.univ (fun x _ => (S.frame_deriv i j x w).const_mul (S.post y x))

omit [NeZero k] in
theorem visible_at (c e : Bit) (i j : Fin k) (f : S.InputFn n) (V : Basis k) (t : Tape k n)
    (s : Release k) (w : S.Wire) :
    memory (X := S.FrontReg) (Y := S.FrontReg) (S.visible c e i j) f V (t,s,w) =
      (S.d (c,i) (e,j) *ᵥ fun x => f V (t,s,x)) w := by
  rw [memory_at]
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,visible,Matrix.one_apply,ite_mul]

theorem finish_derivative {f : S.InputFn n} {v : Packed L k n S.FrontReg}
    (h : Tracks a f v) (c e : Bit) (i j : Fin k) :
    derivative (c,i) (e,j) (S.finish f) =
      S.finish (derivative (c,i) (e,j) f + memory (S.visible c e i j) f) := by
  funext V y
  let t := Fin.init y.1
  let r := y.1 (Fin.last n)
  let h₁ (w : S.Wire) := (S.deliver_deriv (c,i) (e,j) y.2 w).mul
    ((h.regular (t,r,w)).hasD (c,i) (e,j))
  have hh := congrFun (Haar.HasD.sum Finset.univ (fun w _ => h₁ w)).deriv V
  let U (w : S.Wire) := f V (t,r,w)
  let R (w : S.Wire) := derivative (c,i) (e,j) f V (t,r,w)
  have he : (fun w => (derivative (c,i) (e,j) f + memory (Y := S.FrontReg)
      (S.visible c e i j) f) V (t,r,w)) = R + S.d (c,i) (e,j) *ᵥ U := by
    funext w
    rw [Pi.add_apply,Pi.add_apply,S.visible_at]
    rfl
  change _ = (S.deliver V *ᵥ (fun w => (derivative (c,i) (e,j) f + memory (Y := S.FrontReg)
    (S.visible c e i j) f) V (t,r,w))) y.2
  rw [he,Matrix.mulVec_add,Matrix.mulVec_mulVec,Pi.add_apply]
  rw [derivative]
  refine hh.trans ?_
  rw [Finset.sum_add_distrib,add_comm]
  rfl

end Slot

end QuantumSwitch.Accuracy.Optimal.Moments
