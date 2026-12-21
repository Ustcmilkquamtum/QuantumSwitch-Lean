import Accuracy.Optimal.Precision.CaptureClose

/-!
# The simulator's output guarantees for the differentiated comparison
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

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    [NeZero k] [NeZero K] {C : Circuit k K n} {ε : ℝ} (S : Capture C X)
    (G : Geometry k) (O : Angles k K) (a : Tag K) (b c : Bit)

omit [NeZero k] [NeZero K] in
theorem complement_ab (w : World k K) :
    1 - proj a 0 c w ⊗ₖ (1 : CMatrix (Fin k)) = complementAB a (frames w) c := by
  rw [complementAB,upper,lower,includeAnswer,includeAnswer,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one,Matrix.mul_one,← Matrix.add_kronecker]
  rfl

omit [NeZero k] [NeZero K] in
theorem complement_ba (w : World k K) :
    1 - proj a 1 c w ⊗ₖ (1 : CMatrix (Fin k)) = complementBA a (frames w) c := by
  rw [complementBA,other,includeAnswer,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,Matrix.mul_one]
  rfl

theorem residual (h : Simulates C ε) :
    ((S.wave G O (a,b,c)).field - project a b c (S.wave G O (a,b,c)).field).mass ≤ ε := by
  refine Film.mass_le fun w => ?_
  let v := S.emit (a,b,c) (source C G O (frames w))
  change weight (v - (proj a b c w ⊗ₖ (1 : CMatrix (Hidden k X))) *ᵥ v) ≤ ε
  unfold v
  rw [emit_error]
  rcases (show b = 0 ∨ b = 1 by fin_cases b <;> decide) with rfl|rfl
  · rw [complement_ab]
    exact h.residualAB G O (frames w) a c
  · rw [complement_ba]
    exact h.residualBA G O (frames w) a c

theorem strip_eq (D : Lens K) (w : World k K) :
    D.strip c (S.wave G O (a,b,c)).field w =
      S.close (decode (source C G O (frames w)) (a,b,c)
        (includeAnswer D.a D.b D.s (w D.l) c)ᴴ) := by
  rw [includeAnswer,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  exact S.emit_visible _ _ _

theorem strips_control (h : Simulates C ε) (hε : 0 ≤ ε) :
    ((side a).strip c (S.wave G O (a,0,c)).field -
      Film.act (ends X (bell 2 • swap k)) ((back a).strip c (S.wave G O (a,1,c)).field)).mass ≤
        16*ε := by
  refine Film.mass_le fun w => ?_
  rw [ContinuousMap.sub_apply,Film.act_at,strip_eq,strip_eq,close_apply,← close_sub,close_weight]
  exact h.controls hε G O (frames w) a c

end Capture

end QuantumSwitch.Accuracy.Optimal.Precision
