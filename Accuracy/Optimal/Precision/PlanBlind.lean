import Accuracy.Optimal.Precision.PlanPull

/-!
# Local marks for the compensated and dark derivatives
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

open Moments Transcript World

namespace PhysicalPlan

variable {q : ℕ} {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
  (L : PhysicalPlan C P d)
  [NeZero k] [NeZero K] (G : Geometry k) (O : Angles k K)
  (F : Frames k K) (p : Trial K)


omit [NeZero k] [NeZero K] in
theorem gramA (s : Fin q) (A M : Box k K) :
    (L.first A s)ᴴ * L.first M s =
      (1 : CMatrix (Transcript k s.val s.val)) ⊗ₖ
        (((L.deck.gate s).Uᴴ *
          (mixed A M ⊗ₖ (1 : CMatrix (L.deck.gate s).R)) * (L.deck.gate s).U) ⊗ₖ
          (1 : CMatrix (L.tapes.live s.castSucc))) := by
  rw [first,first,rollout_gram _ _ _ (L.tapes.isoA s),(L.deck.gate s).gram_first]

omit [NeZero k] [NeZero K] in
theorem gramB (s : Fin q) (A M : Box k K) :
    (L.second A s)ᴴ * L.second M s =
      (1 : CMatrix (Transcript k (s.val+1) s.val)) ⊗ₖ
        (((L.deck.gate s).Vᴴ *
          (mixed A M ⊗ₖ (1 : CMatrix (L.deck.gate s).S)) * (L.deck.gate s).V) ⊗ₖ
          (1 : CMatrix (L.tapes.mid s))) := by
  rw [second,second,rollout_gram _ _ _ (L.tapes.isoB s),(L.deck.gate s).gram_second]

theorem markA (s : Fin q) {M : Box k K} (h : mixed (boxA G O F) M = 0) :
    (L.plan G O F).filtration.Mark (atA s) (L.insertA G O F s M) := by
  refine ((L.plan G O F).siteA s).blind ?_
  change (L.first (boxA G O F) s)ᴴ * L.first M s = 0
  rw [L.gramA,h,Matrix.zero_kronecker,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.zero_kronecker,Matrix.kronecker_zero]

theorem markB (s : Fin q) {M : Box k K} (h : mixed (boxB F) M = 0) :
    (L.plan G O F).filtration.Mark (atB s) (L.insertB G O F s M) := by
  refine ((L.plan G O F).siteB s).blind ?_
  change (L.second (boxB F) s)ᴴ * L.second M s = 0
  rw [L.gramB,h,Matrix.zero_kronecker,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.zero_kronecker,Matrix.kronecker_zero]

theorem corrected_A (s : Fin q) (c e : Bit) (l : Pair k) :
    (L.plan G O F).filtration.Mark (atA s)
      (L.insertA G O F s (fixedA G O F c e l)) :=
  L.markA G O F s (fixedA_blind G O F c e l)

theorem corrected_B (s : Fin q) {c e : Bit} (h : c ≠ e) (l : Pair k) :
    (L.plan G O F).filtration.Mark (atB s)
      (L.insertB G O F s (fixedB G O F c e l)) :=
  L.markB G O F s (fixedB_blind G O F c e l h)

theorem dark_B (s : Fin q) {c e : Bit} (h : c ≠ e) (l : Pair k) :
    (L.plan G O F).filtration.Mark (atB s)
      (L.insertB G O F s (dB (B K) F c e l)) :=
  L.markB G O F s (answer_B_blind F c e l h)

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
