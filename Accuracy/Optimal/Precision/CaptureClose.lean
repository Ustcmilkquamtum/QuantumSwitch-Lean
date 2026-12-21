import Accuracy.Optimal.Precision.Capture

/-!
# Transporting visible and reference operators through the private storage
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open World Film Target

namespace Capture

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ}
    {C : Circuit k K n} (S : Capture C X)

omit [Fintype Z] in
theorem close_sub (f g : Trace C × (Z × Fin k) → ℂ) :
    S.close (f-g) = S.close f - S.close g := by
  funext u
  simp [close,mul_sub,Finset.sum_sub_distrib]

theorem close_weight (f : Trace C × (Z × Fin k) → ℂ) :
    weight (S.close f) = weight f := by
  have hi (z : Z) (r : Fin k) :
      (∑ x : X, ‖S.close f (z,x,r)‖^2) = ∑ t, ‖f (t,z,r)‖^2 :=
    iso_weight S.iso (fun t => f (t,z,r))
  unfold weight
  conv => lhs; rw [Fintype.sum_prod_type]
  conv => rhs; rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := X) (α₂ := Fin k),
    Fintype.sum_prod_type (α₁ := Z) (α₂ := Fin k)]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := Trace C))]
  exact Finset.sum_congr rfl (fun i _ => hi z i)

variable [DecidableEq X]

def ends (X : Type) [DecidableEq X] (D : Matrix (Y × Fin k) (Z × Fin k) ℂ) :
    Matrix (Y × Hidden k X) (Z × Hidden k X) ℂ :=
  Matrix.of fun u v => if u.2.1 = v.2.1 then D (u.1,u.2.2) (v.1,v.2.2) else 0

omit [Fintype Y] in
theorem close_apply (D : Matrix (Y × Fin k) (Z × Fin k) ℂ)
    (f : Trace C × (Z × Fin k) → ℂ) :
    ends X D *ᵥ S.close f = S.close fun t => (D *ᵥ fun i => f (t.1,i)) t.2 := by
  funext u
  simp only [ends,Matrix.mulVec,dotProduct,close,Matrix.of_apply,
    Fintype.sum_prod_type (α₁ := Z) (α₂ := Hidden k X),
    Fintype.sum_prod_type (α₁ := X) (α₂ := Fin k),
    Fintype.sum_prod_type (α₁ := Z) (α₂ := Fin k),
    ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Trace C))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem ends_tensor (M : Matrix Y Z ℂ) :
    ends X (M ⊗ₖ (1 : CMatrix (Fin k))) = M ⊗ₖ (1 : CMatrix (Hidden k X)) := by
  ext ⟨y,x,i⟩ ⟨z,w,j⟩
  by_cases h : x = w <;> simp [ends,Matrix.one_apply,h]

omit [Fintype Y] in
theorem emit_decode (D : Matrix (Y × Fin k) (External k K) ℂ) (t : Trial K)
    (P : Operators C) :
    ends X D *ᵥ S.emit t P = S.close (decode P t D) :=
  S.close_apply D _

omit [Fintype Y] in
theorem emit_visible (M : Matrix Y (WireOut k K) ℂ) (t : Trial K) (P : Operators C) :
    (M ⊗ₖ (1 : CMatrix (Hidden k X))) *ᵥ S.emit t P =
      S.close (decode P t (M ⊗ₖ (1 : CMatrix (Fin k)))) := by
  rw [← ends_tensor,emit_decode]

theorem emit_error (M : CMatrix (WireOut k K)) (t : Trial K) (P : Operators C) :
    weight (S.emit t P - (M ⊗ₖ (1 : CMatrix (Hidden k X))) *ᵥ S.emit t P) =
    weight (decode P t (1 - M ⊗ₖ (1 : CMatrix (Fin k)))) := by
  rw [emit_visible,← S.close_weight (decode _ _ _)]
  congr 1
  rw [show decode P t (1 - M ⊗ₖ (1 : CMatrix (Fin k))) =
        (fun e => runVec P (input k t) e.1 e.2) -
          decode P t (M ⊗ₖ (1 : CMatrix (Fin k))) by
        funext e; simp [decode,Matrix.sub_mulVec],
      S.close_sub]
  rfl

end Capture

end QuantumSwitch.Accuracy.Optimal.Precision
