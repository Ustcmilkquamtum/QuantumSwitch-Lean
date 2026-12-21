import Accuracy.Optimal.Moderate.Energy
import Accuracy.Optimal.Moderate.Paint

/-! # Conditional expectation of one test or helper readout -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

variable {A B : Type} {C : Protocol k n}


open scoped MatrixOrder ComplexOrder
variable [Fintype A] [Fintype B]

open Gaussian
variable [DecidableEq A] [DecidableEq B] {w : Fin k → ℂ}

def tint (w : Fin k → ℂ) := CFC.sqrt (boost w (1/8))

theorem tint_sq (w : Fin k → ℂ) : (tint w)ᴴ * tint w = boost w (1/8) := by
  let P := boost w (1/8)
  have hp : 0 ≤ P := boost_pos w (by norm_num)
  have h : (CFC.sqrt P)ᴴ = CFC.sqrt P := (CFC.sqrt_nonneg P).posSemidef.isHermitian
  change (CFC.sqrt P)ᴴ * CFC.sqrt P = P
  rw [h,CFC.sqrt_mul_sqrt_self P hp]

theorem tint_energy (b : Bool) (s t : Fin n) (N : CMatrix A)
    (w : Fin k → ℂ) (u : Batch C A) :
    energy t N (if b then insideX s (tint w) u else u) =
      (overlap u (stageX s ((if b then boost w (1/8) else 1) ⊗ₖ N) u)).re := by
  rw [energy_at t s]
  cases b
  · rfl
  · simp only [ite_true,insideX,energy]
    have he (P : CMatrix (Fin k × A)) (v : Batch C A) :
        overlap (stageX s P u) v = overlap u (stageX s Pᴴ v) := by
      rw [stageX_adjoint,conjTranspose_conjTranspose]
    rw [he]
    rw [stageX_comp,stageX_comp,conjTranspose_kronecker,conjTranspose_one,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,
      Matrix.one_mul,Matrix.mul_one,tint_sq]

variable [NeZero k]

theorem energy_submit {I : Finset (Fin n)} (hs : s ∉ I) (t : Fin n)
    (w : Fin k → ℂ) (D : Geometry k) (f : Flag) (b : Bool)
    (M : Matrix (Fin k × B) (Fin k × A) ℂ) (N : CMatrix B) (u : Batch C A) :
    let a := readSlot C s D f (paint I (tint w) u)
    energy t N (paint (submit b s I) (tint w) (stageX s M (readSlot C s D f u))) =
      (overlap a (stageX s (Mᴴ * ((if b then boost w (1/8) else 1) ⊗ₖ N) * M) a)).re := by
  intro a
  have he : paint (submit b s I) (tint w) (stageX s M (readSlot C s D f u)) =
      if b then insideX s (tint w) (stageX s M a) else stageX s M a := by
    cases b <;> simp only [submit,Bool.false_eq_true,ite_false,ite_true,paint_insert hs,
      paint_comm hs,paint_read hs,a]
  rw [he,tint_energy,← stageX_comp,← stageX_comp,stageX_adjoint s Mᴴ,
    conjTranspose_conjTranspose]

namespace Thresholds

variable (R : Thresholds k)

theorem read_step (d : Bit) (z : Config k) (t : Fin n) (hw : lengthSq w ≤ 1)
    {I : Finset (Fin n)} (hs : s ∉ I) (D : Geometry k)
    {u : Batch C (Memory z)} (hu : Vacant s u) :
    ∑ f, ∑ r : R.Outcome z (taskAt f),
      energy t (R.value d (R.after z (taskAt f) r) w)
        (paint (submit (R.mark .pass d z (taskAt f) r) s I) (tint w)
          (stageX s (R.op z (taskAt f) r) (readSlot C s D f u))) ≤
      energy t (R.value d z w) (paint I (tint w) u) := by
  rw [← read_energy t s (R.value_pos d z hw) D (hu.paint hs _)]
  refine Finset.sum_le_sum fun f _ => ?_
  simp only [energy_submit hs,← Complex.re_sum,← overlap_sum_right,← stageX_sum]
  rw [energy_at t s]
  exact stageX_mono s (R.pull_value d z (taskAt f) hw) _

end Thresholds


end QuantumSwitch.Accuracy.Optimal.Moderate
