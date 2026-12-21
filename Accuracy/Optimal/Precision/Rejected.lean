import Accuracy.Optimal.Precision.PlanCancel

/-!
# The projection onto a prohibited X component

The surviving subspace belongs to the bank before the A query. It is
fixed only after reading that history and the group of the release.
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

open Moments Shared Transcript

theorem expose_mul (A D : CMatrix (Record k)) :
    expose A * expose D = expose (A*D) := by
  ext (i|i) (j|j) <;> simp [expose,Matrix.mul_apply,Fintype.sum_option]

def rejected (a : Tag K) (D : Bank k K) :=
  expose (1 - projX (fun b => D.Px (angle a b)))

theorem rejected_proj (a : Tag K) (D : Bank k K) :
    IsStarProjection (rejected a D) := by
  have hp : IsStarProjection (projX (fun b => D.Px (angle a b))) :=
    ⟨projX_idempotent (fun _ => (D.allX _).projection.isIdempotentElem.eq),
      projX_hermitian (fun _ => (D.allX _).projection.isSelfAdjoint)⟩
  refine ⟨?_,?_⟩
  · change rejected a D * rejected a D = rejected a D
    rw [rejected,expose_mul,hp.one_sub.isIdempotentElem.eq]
  · change (rejected a D)ᴴ = rejected a D
    rw [rejected,expose_star,show (1 - projX (fun b => D.Px (angle a b)))ᴴ =
      1 - projX (fun b => D.Px (angle a b)) from hp.one_sub.isSelfAdjoint]

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (D : Bank k K) (h : D.charge R q q)

theorem pull_rejected (a : Tag K) (V : BankValue k K R) :
    (S.routeA D h (picks (some a))).pull (rejected a D) V = 0 := by
  rw [pull_A,rejected,expose_none]
  simp only [zero_smul,Finset.sum_const_zero,add_zero,zero_add,testEffect]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · have he : projX (fun b => D.Px (angle a b)) * S.matrix D h (primary a) =
        S.matrix D h (primary a) := (S.ready D h).test_support _ _
    rw [show picks (some a) a = true by simp [picks],shutter_kept,expose_some,keepRaw_back,
      Iso.back,Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,he,sub_self,Matrix.mul_zero]
    have ht : Matrix.fromBlocks (0 : CMatrix (Record k)) 0 0 (0 : CMatrix Unit) = 0 := by
      ext (x|x) (y|y) <;> rfl
    rw [ht,Matrix.zero_kronecker]
  · intro b _ hb
    rw [show picks (some a) b = false by simp [picks,Ne.symm hb],shutter_hidden,expose_none]
    simp [Iso.back]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
