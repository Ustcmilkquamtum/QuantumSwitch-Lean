import Accuracy.Optimal.Precision.TestControl
import Accuracy.Optimal.Precision.GoodTail
import Accuracy.Optimal.Precision.PairBoard

/-! # The first-row cutoff with an idle register -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Shared
open scoped MatrixOrder ComplexOrder

variable {q : ℕ}

theorem GoodTape.cut_projection
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {M : CMatrix X} (h : IsStarProjection M) :
    IsStarProjection (M ⊗ₖ (1 : CMatrix Y)) := by
  refine ⟨?_,?_⟩
  · change _ * _ = _
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,h.isIdempotentElem.eq]
  · change (_ ⊗ₖ _)ᴴ = _
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,show Mᴴ = M from h.isSelfAdjoint]

namespace GoodTape

variable {Y D : Type} [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D]
    {A d : ℝ} {b : Bit} {P Q : CMatrix (Tape k q)}
    (g : GoodTape b A P Q) (hA : 0 ≤ A)
    (E : Y ≃ (Tape k q × Fin k) × D) (s : Finset (Fin q))

include g hA in
theorem cutoff (u : Y → ℂ)
    (hn : ∀ v, 0 ≤ testReal (adjoin E (jointBell b s)) v)
    (hd : ∀ v, testReal (adjoin E (jointBell b s)) v ≤ d * weight v) :
    testReal (adjoin E (jointBell b s)) u ≤ 2*(A * weight u +
        d * weight ((1-adjoin E (P ⊗ₖ (1 : CMatrix (Fin k)))) *ᵥ u)) := by
  apply testReal_cap (adjoin.projection _ (cut_projection g.before)) _
    (adjoin.projection E (cut_projection g.after)) _ hA hn hd
  · rw [adjoin.mul,← Matrix.mul_kronecker_mul,g.covers,Matrix.one_mul]
  · rw [adjoin.mul,adjoin.mul]
    simpa only [adjoin.scale,adjoin.one] using! adjoin.mono E (g.bell s)

end GoodTape

theorem weight_split {X : Type} [Fintype X] [DecidableEq X]
    (M : CMatrix X) (u : Fin k → X → ℂ) :
    weight ((1-(1 : CMatrix (Fin k)) ⊗ₖ M) *ᵥ uncurry u) =
      ∑ y, weight ((1-M) *ᵥ u y) := by
  rw [weight_prod]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  funext x
  rw [Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.one_mulVec,Pi.sub_apply,Pi.sub_apply]
  congr 1
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  simp [Matrix.mulVec,dotProduct,Matrix.one_apply,ite_mul]

theorem full_input {X : Type} [Fintype X] (v : Fin k × X → ℂ) :
    weight v = ∑ y, weight (curry v y) := weight_prod v

theorem line_public {X : Type} [Fintype X] {n : ℕ} (D : Finset (Fin n))
    (L : Fin n → Fin k → Fin k → CMatrix X) (v : Fin k × X → ℂ) :
    testReal (∑ t ∈ D, ∑ y, ∑ z, columnUnit (y,z) ⊗ₖ L t y z) v =
      ∑ t ∈ D, testLine (L t) (curry v) := by
  rw [testReal_sum]
  exact Finset.sum_congr rfl fun t _ => (line_as_real (L t) (curry v)).symm

end QuantumSwitch.Accuracy.Optimal.Precision
