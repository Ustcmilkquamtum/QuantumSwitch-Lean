import Accuracy.Optimal.Precision.Signed.Account
import Accuracy.Optimal.Precision.Signed.PriceSpec

/-! # Only the external memory changes in the final decoder -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable [NeZero k] [NeZero K] {C : Circuit k K (2*q)}
    (S : Setting k K q R) (a : Tag K) (M : Experiment C) (F : Frames k K) (p : Trial K)

theorem discard {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (P : CMatrix X) {B : Matrix Z Y ℂ} (h : Bound 1 B) (v : X × Y → ℂ) :
    weight ((P ⊗ₖ (1 : CMatrix Z)) *ᵥ ((1 : CMatrix X) ⊗ₖ B) *ᵥ v) ≤
      weight ((P ⊗ₖ (1 : CMatrix Y)) *ᵥ v) := by
  have he := h.tensor_left (Z := X) ((P ⊗ₖ (1 : CMatrix Y)) *ᵥ v)
  rw [Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,one_mul] at he
  rw [Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  exact he

variable (P : CMatrix (Tape k q))

theorem fixed_cost (w : World k K) :
    weight ((P ⊗ₖ (1 : CMatrix (S.Rest C a))) *ᵥ
      S.fixedField C a p w (w (World.A K))) ≤
    weight ((P ⊗ₖ (1 : CMatrix (process S a M (World.frames w) p).Last)) *ᵥ
      (process S a M (World.frames w) p).run (w (World.A K))) := by
  rw [S.field_eq]
  refine (discard _ (S.regroup_bound C a) _).trans ?_
  unfold Setting.allField
  rw [Recording.watched_eq _ _ _ _ _ _ _ M]
  have he : Bound 1 (1 : CMatrix (External k K)) := iso_bound (by simp)
  exact discard P (M.finish_bound (S.campaign a) he) _

theorem lifted_cost (w : World k K) :
    weight (Film.act (liftPrice S C a P) (S.packet C a p).field w) =
    weight ((P ⊗ₖ (1 : CMatrix (S.Rest C a))) *ᵥ
      S.fixedField C a p w (w (World.A K))) := by
  rw [Film.act_at,Setting.fixedField,Function.update_eq_self]
  refine relabel_weight (S.dropTape C a).symm (S.dropTape C a).symm ?_ _
  intro i j
  rfl


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
