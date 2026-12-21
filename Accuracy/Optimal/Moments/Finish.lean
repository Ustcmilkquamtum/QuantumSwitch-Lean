import Accuracy.Optimal.Moments.FrontWave

/-! # Putting the last frame back into the circuit -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

omit [NeZero k] in
theorem collective_last (A : CMatrix (Release k)) (r s : Release k) (v w : Tape k n) :
    collectiveOp (n+1) A (Fin.snoc v r) (Fin.snoc w s) =
      collectiveOp n A v w * (1 : CMatrix (Release k)) r s +
        (1 : CMatrix (Tape k n)) v w * A r s := by
  have h := Tangent.tensorPower (n+1) A (Fin.snoc v r) (Fin.snoc w s)
  have g := (Tangent.tensorPower n A v w).mul (Tangent.affine 1 A r s)
  simp only [power_last] at h
  simp only [zero_smul,add_zero,power_one] at g
  exact h.unique g

omit [NeZero k] in
theorem memory_at (M : Matrix Y X ℂ) (f : FrameFn k n X) (V : Basis k)
    (t : Tape k n) (y : Y) :
    memory M f V (t,y) = (M *ᵥ fun x => f V (t,x)) y := by
  simp [memory,perform,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

omit [NeZero k] in
theorem record_at (M : CMatrix (Tape k n)) (f : FrameFn k n X) (V : Basis k)
    (t : Tape k n) (x : X) :
    recordAction M f V (t,x) = ∑ s, M t s * f V (s,x) := by
  simp [recordAction,perform,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,
    ite_mul,mul_ite]

namespace Slot
variable (S : Slot k X Y)

def deliver (V : Basis k) := S.post * S.frame V.val

def finish (f : S.InputFn n) : FrameFn k (n+1) Y :=
  fun V p => (S.deliver V *ᵥ (fun w => f V (Fin.init p.1,p.1 (Fin.last n),w))) p.2

omit [NeZero k] in
theorem finish_at (f : S.InputFn n) (V : Basis k) (t : Tape k n) (r : Release k) (y : Y) :
    S.finish f V (Fin.snoc t r,y) = (S.deliver V *ᵥ (fun w => f V (t,r,w))) y := by
  simp [finish]

omit [NeZero k] in
theorem finish_add (f g : S.InputFn n) : S.finish (f+g) = S.finish f + S.finish g := by
  funext V p
  simp [finish,Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib]

omit [NeZero k] in
theorem finish_scale (z : ℂ) (f : S.InputFn n) : S.finish (z • f) = z • S.finish f := by
  funext V p
  simp [finish,Matrix.mulVec,dotProduct,mul_left_comm,Finset.mul_sum]

omit [NeZero k] in
theorem finish_sum {I : Type} (s : Finset I) (f : I → S.InputFn n) :
    S.finish (∑ i ∈ s, f i) = ∑ i ∈ s, S.finish (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext V p; simp [finish,Matrix.mulVec,dotProduct]
  | insert _ _ hn ih => rw [Finset.sum_insert hn,Finset.sum_insert hn,finish_add,ih]

omit [NeZero k] in
theorem deliver_iso (h : S.Isometric) (V : Basis k) : (S.deliver V)ᴴ * S.deliver V = 1 := by
  rw [deliver,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc S.postᴴ,
    h.2,Matrix.one_mul,S.frame_iso]

omit [NeZero k] in
theorem finish_weight (h : S.Isometric) (f : S.InputFn n) (V : Basis k) :
    weight (S.finish f V) = weight (f V) := by
  have he (t : Tape k n) (r : Release k) :
      weight (S.deliver V *ᵥ fun w => f V (t,r,w)) = weight (fun w => f V (t,r,w)) := by
    rw [← energy_one (S.deliver V *ᵥ _),energy_pull,Matrix.mul_one,S.deliver_iso h V,energy_one]
  rw [← weight_reindex (peel (Release k) Y n),weight_prod,weight_prod (f V)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [weight_prod,weight_prod]
  exact Finset.sum_congr rfl fun r _ => by simpa only [peel,Equiv.coe_fn_mk,finish_at] using he t r

theorem finish_size (h : S.Isometric) (f : S.InputFn n) :
    sizeField (S.finish f) = sizeField f := by
  unfold sizeField
  simp only [finish_weight S h]

end Slot

end QuantumSwitch.Accuracy.Optimal.Moments
