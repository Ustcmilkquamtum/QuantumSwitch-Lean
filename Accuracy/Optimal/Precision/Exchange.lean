import Accuracy.Optimal.Precision.Marks

/-!
# Exchange of the visible output and the reference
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

open Capture Film

variable {X : Type} [Fintype X] [DecidableEq X] {q : ℕ}

theorem tensor_sum_right {I J G : Type} (s : Finset I)
    (A : CMatrix G) (D : I → CMatrix J) :
    A ⊗ₖ (∑ i ∈ s, D i) = ∑ i ∈ s, A ⊗ₖ D i := by
  ext
  simp [Matrix.sum_apply,Finset.mul_sum]

theorem tensor_sum_left {I J G : Type} (s : Finset I)
    (A : CMatrix G) (D : I → CMatrix J) :
    (∑ i ∈ s, D i) ⊗ₖ A = ∑ i ∈ s, D i ⊗ₖ A := by
  ext
  simp [Matrix.sum_apply,Finset.sum_mul]

namespace Marks

def exchange (k : ℕ) (X : Type) [DecidableEq X] : CMatrix (Fin k × Hidden k X) :=
  ends X (bell 2 • swap k)

def turn (u : Fin k × Hidden k X) : Fin k × Hidden k X := (u.2.2,u.2.1,u.1)

omit [Fintype X] in
theorem exchange_at (u v : Fin k × Hidden k X) :
    exchange k X u v = if u = turn v then bell 2 else 0 := by
  rcases u with ⟨a,x,b⟩
  rcases v with ⟨s,y,t⟩
  simp [exchange,ends,swap,turn]
  split_ifs <;> grind

theorem exchange_pull (A : CMatrix (Fin k × Hidden k X)) (u v : Fin k × Hidden k X) :
    ((exchange k X)ᴴ * A * exchange k X) u v = (2:ℂ)⁻¹ * A (turn u) (turn v) := by
  simp [Matrix.mul_apply,exchange_at,apply_ite (starRingEnd ℂ),ite_mul,mul_ite,conj_bell]
  rw [show (2:ℂ)⁻¹ = bell 2 * bell 2 by simpa using (bell_sq 2).symm]
  ring

theorem exchange_term (Z : CMatrix X) (p r : Pair k) :
    (exchange k X)ᴴ * (columnUnit p ⊗ₖ (Z ⊗ₖ columnUnit r)) * exchange k X =
      (2:ℂ)⁻¹ • (columnUnit r ⊗ₖ (Z ⊗ₖ columnUnit p)) := by
  ext u v
  rw [exchange_pull]
  simp only [Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,turn]
  ring

theorem exchange_pair (D : Marks k q X) :
    (exchange k X)ᴴ * MarkArray.endpoint D.ordered * exchange k X =
      (2:ℂ)⁻¹ • MarkArray.endpoint D.reverse := by
  simp only [MarkArray.endpoint,ordered,reverse,Matrix.kronecker_smul,
    tensor_sum_right,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,exchange_term,Finset.smul_sum]
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem exchange_reward [NeZero k] (D : Marks k q X)
    (x y : Film k K (Fin k × Hidden k X)) :
    (act (exchange k X) x).duet (act (MarkArray.endpoint D.ordered) (act (exchange k X) y)) =
      (2:ℂ)⁻¹ * x.duet (act (MarkArray.endpoint D.reverse) y) := by
  have hm := duet_act (exchange k X)ᴴ x
    (act (MarkArray.endpoint D.ordered) (act (exchange k X) y))
  rw [Matrix.conjTranspose_conjTranspose] at hm
  rw [← hm,compose,compose,exchange_pair,act_scale,duet_smul_right]

end Marks

end QuantumSwitch.Accuracy.Optimal.Precision
