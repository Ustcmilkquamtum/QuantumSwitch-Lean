import Accuracy.Optimal.Moments.FinishPair

/-! # The weighted field at a physical cut -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

namespace Axes
variable (u : Axes k)

def shade (n : ℕ) (s : ℝ) : CMatrix (Tape k n) := power n (strengthChange u.select s)

omit [NeZero k] in
theorem shade_add (s t : ℝ) : u.shade n s * u.shade n t = u.shade n (s+t) := by
  rw [shade,shade,shade,power_mul,strength_add u.select_sq]

omit [NeZero k] in
@[simp] theorem shade_zero : u.shade n 0 = 1 := by rw [shade,strength_zero,power_one]

omit [NeZero k] in
theorem shade_adj (s : ℝ) : (u.shade n s)ᴴ = u.shade n s := by
  rw [shade,power_adjoint,strength_adj u.select_adjoint]

omit [NeZero k] in
theorem shade_comm (s : ℝ) (g : CMatrix (Data k)) :
    Commute (u.shade n s) ((u.rep n).act g) := by
  change Commute (power n (strengthChange u.select s)) (power n (u.represent g))
  have h : Commute u.select (u.represent g) := by
    unfold Commute SemiconjBy represent
    rw [mul_add,add_mul,mul_sub,sub_mul,mul_one,one_mul,u.select_left,u.select_right]
  unfold Commute SemiconjBy
  rw [power_mul,power_mul,(strength_comm h s).eq]

omit [NeZero k] in
theorem shade_local (W : Type) [DecidableEq W] (s : ℝ) :
    strengthChange u.select s ⊗ₖ (1 : CMatrix W) = strengthChange (u.markProj W) s := by
  rw [strengthChange,Matrix.add_kronecker,Matrix.one_kronecker_one,Matrix.smul_kronecker,
    strengthChange,markProj]

end Axes

namespace Chain

variable (P : Chain k q)
def fieldAt (t : Fin (q+1)) : FrameFn k t.val (P.X t) := fun V => P.state V t

def atCut (u : Axes k) (s : ℝ) (t : Fin (q+1)) : FrameFn k t.val (P.X t) :=
  recordAction (u.shade t.val s) (P.fieldAt t)

namespace Split

variable {P} (D : P.Split)

omit [NeZero k] in
theorem fieldAt_succ (i : Fin q) :
    P.fieldAt i.succ = (D.slot i).finish (memory (Y := (D.slot i).FrontReg)
      (D.slot i).pre (P.fieldAt i.castSucc)) := by
  funext V ⟨p,y⟩
  obtain ⟨⟨t,s⟩,ht⟩ := (snocTape k i.val).surjective p
  change Fin.snoc t s = p at ht
  rw [← ht,Slot.finish_at]
  change P.state V i.succ (P.peelAt i (t,s,y)) = _
  rw [Chain.state_last,D.same,Slot.eval_eq]
  simp only [Matrix.mulVec,dotProduct,Slot.install_apply,Slot.deliver,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [memory_at (Y := (D.slot i).FrontReg)]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc,fieldAt]

omit [NeZero k] in
theorem atCut_succ (u : Axes k) (s : ℝ) (i : Fin q) :
    P.atCut u s i.succ = (D.slot i).finish (memory
      (X := (D.slot i).FrontReg) (Y := (D.slot i).FrontReg)
      (strengthChange ((D.slot i).screen u) s)
      (memory (D.slot i).pre (P.atCut u s i.castSucc))) := by
  rw [atCut,D.fieldAt_succ,Axes.shade]
  erw [Slot.finish_power (n := i.val) (D.slot i),Axes.shade_local,record_memory]
  rfl

end Split
end Chain

end QuantumSwitch.Accuracy.Optimal.Moments
