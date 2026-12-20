import Paper.Lower.Environment.Lift
import Paper.Lower.Environment.Domination

/-!
# Monotonicity of observable expectations on active records
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open scoped MatrixOrder ComplexOrder

variable {E R Z : Type} [Fintype E] [DecidableEq E] [Nonempty E]
  [Fintype R] [DecidableEq R] [Fintype Z]
  {T X Y : Register} {n s : ℕ} (c : Comb T X Y n)
  (ι : R ↪ E) (e : Fin s ↪o Fin n) (v : Space c E Z → ℂ)

omit [DecidableEq R] in
theorem lift_positive {M : CMatrix (Words s R)} (h : M.PosSemidef) :
    0 ≤ (overlap v (lift c ι e M v)).re := by
  let i : Words s E := Classical.arbitrary _
  let B : Block (Space c E Z) (Words s E) := records c e
  have hp := inflate_pos (words ι s) h
  change 0 ≤ (overlap v (B.act (inflate (words ι s) M) v)).re
  rw [overlap, B.spread i, Complex.re_sum]
  refine Finset.sum_nonneg fun z _ => ?_
  simp only [Block.act_on]
  exact (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg (v ∘ B.put z))).1

omit [DecidableEq R] in
theorem lift_mono {M N : CMatrix (Words s R)} (h : M ≤ N) :
    (overlap v (lift c ι e M v)).re ≤ (overlap v (lift c ι e N v)).re := by
  have h' := lift_positive c ι e v (Matrix.le_iff.mp h)
  rwa [lift_sub, overlap_sub_right, Complex.sub_re, sub_nonneg] at h'

theorem lift_expectation {M : CMatrix (Words s R)} (h : IsTest M) :
    (overlap v (lift c ι e M v)).re = weight (lift c ι e M v) := by
  rw [(lift_projector c ι e h.adj h.sq).expectation, Complex.ofReal_re]

theorem lift_sum_le {I : Type} [Fintype I] {P : I → CMatrix (Words s R)}
    {M : CMatrix (Words s R)} (hM : IsTest M) (hP : ∀ i, IsTest (P i))
    (h : M ≤ ∑ i, P i) :
    weight (lift c ι e M v) ≤ ∑ i, weight (lift c ι e (P i) v) := by
  have hh := lift_mono c ι e v h
  rw [lift_sum, overlap_sum_right, Complex.re_sum, lift_expectation c ι e v hM] at hh
  simpa only [lift_expectation c ι e v (hP _)] using hh

def evaluate : CMatrix (Words s R) →ₗ[ℂ] ℂ where
  toFun M := overlap v (liftLinear c ι e M v)
  map_add' M N := by rw [map_add, LinearMap.add_apply, overlap_add_right]
  map_smul' r M := by rw [map_smul, LinearMap.smul_apply, overlap_smul_right]; rfl

omit [Nonempty E] [DecidableEq R] in
theorem evaluate_apply (M : CMatrix (Words s R)) :
    evaluate c ι e v M = overlap v (lift c ι e M v) := rfl

end

end QuantumSwitch.Paper.Lower.Environment
