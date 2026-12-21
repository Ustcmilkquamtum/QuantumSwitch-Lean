import Accuracy.Optimal.Moments.Finish

/-! # Pulling a tensor or a generator past the new answer -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

def snocTape (k n : ℕ) : Tape k n × Release k ≃ Tape k (n+1) :=
  ⟨fun i => Fin.snoc i.1 i.2,fun t => (Fin.init t,t (Fin.last n)),
   fun _ => by simp,fun _ => by simp⟩

namespace Slot
variable (S : Slot k X Y)

omit [NeZero k] in
theorem finish_record (f : S.InputFn n) (B : CMatrix (Tape k (n+1))) (g : S.InputFn n)
    (hg : ∀ (V : Basis k) (t : Tape k n) (r : Release k) (w : S.Wire),
      g V (t,r,w) = ∑ l, ∑ s, B (Fin.snoc t r) (Fin.snoc l s) * f V (l,s,w)) :
    recordAction B (S.finish f) = S.finish g := by
  funext V ⟨p,y⟩
  obtain ⟨⟨t,r⟩,ht⟩ := (snocTape k n).surjective p
  change Fin.snoc t r = p at ht
  rw [← ht,record_at,← (snocTape k n).sum_comp,Fintype.sum_prod_type,finish_at]
  simp only [snocTape,Equiv.coe_fn_mk,finish_at,Matrix.mulVec,dotProduct,hg,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [NeZero k] in
theorem fresh_at (B : CMatrix (Release k)) (f : S.InputFn n) (V : Basis k)
    (t : Tape k n) (r : Release k) (w : S.Wire) :
    memory (X := S.FrontReg) (Y := S.FrontReg) (B ⊗ₖ (1 : CMatrix S.Wire)) f V (t,r,w) =
      ∑ s, B r s * f V (t,s,w) := by
  rw [memory_at]
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

omit [NeZero k] in
theorem finish_power (f : S.InputFn n) (B : CMatrix (Release k)) :
    recordAction (power (n+1) B) (S.finish f) =
      S.finish (memory (B ⊗ₖ (1 : CMatrix S.Wire)) (recordAction (power n B) f)) := by
  apply S.finish_record
  intro V t r w
  rw [fresh_at]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [record_at (X := S.FrontReg),Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [power_last]
  ring

omit [NeZero k] in
theorem finish_gen (f : S.InputFn n) (u : Axes k) (c e : Bit) (i j : Fin k) :
    recordAction ((u.rep (n+1)).unit (c,i) (e,j)) (S.finish f) =
      S.finish (recordAction ((u.rep n).unit (c,i) (e,j)) f +
        memory (u.markStep S.Wire c e i j) f) := by
  apply S.finish_record
  intro V t r w
  rw [Pi.add_apply,Pi.add_apply,record_at,Axes.markStep,fresh_at]
  change (∑ l, collectiveOp n (u.unitOp (c,i) (e,j)) t l * f V (l,r,w)) + _ =
    ∑ l, ∑ s, collectiveOp (n+1) (u.unitOp (c,i) (e,j)) (Fin.snoc t r)
      (Fin.snoc l s) * f V (l,s,w)
  simp [collective_last,add_mul,Matrix.one_apply,mul_ite,ite_mul,Finset.sum_add_distrib,
    Finset.sum_ite_irrel]

end Slot

end QuantumSwitch.Accuracy.Optimal.Moments
