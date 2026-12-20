import Accuracy.Allocation.Factorial.AtCut
import Accuracy.Allocation.Factorial.Specified
import Accuracy.Allocation.Physical.Factored
import Accuracy.Allocation.Physical.Replace
import Accuracy.Allocation.Physical.Late

/-!
# Inputs to S3.2 via the factorial-moment argument of the draft

Only the sum of the Bell data coefficients uses the change of measure.
For the other three experiments we count prescribed erasures directly.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Factorial

open Matrix QIT Score Physical Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {T : Register} {M N : ℕ} {p : ℝ}

theorem properties {C : Layout I T} {c : SwitchCircuit T M N} {G : Tracks I T}
    {Z : CMatrix (Pair I)} (hG : Expansion C p c G)
    (hp : 0 ≤ p) (hp' : p ≤ 1/4) (hm : M*p ≤ dim I) (hz : ‖Z‖ ≤ 1/2)
    (ht : ∀ e : Color, (∑ j, mass (a C (rescaled M p (record G Z)) e j)) ≤ 8) :
    PhysicalProperties C (record G Z) Z M N p := by
  have h₁ : p ≤ 1 := by linarith
  have hc : 5 * (N:ℝ) ≤ 1000 * (N:ℝ) :=
    mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  exact ⟨fun e => (opened_moment hG hp h₁ hz hm e).trans hc,
    fun b e => (inserted_moment hG hp h₁ hz hm b e).trans hc,
    fun b => (replacement_moment hG hp h₁ hz hm b).trans hc,
    late_identity C G hG.valid hz, cut_identity C G hG.valid hz,
    fun e => sum_tilt C _ hp hp' e (ht e)⟩

theorem physical (C : Layout I T) (c : SwitchCircuit T M N)
    (hp : 0 < p) (hp' : p ≤ 1/4) (hm : M*p ≤ dim I) :
    ∃ H : History, ∃ W : CMatrix (Pair I) → SlotsMap I T H,
      factorized C W ∧ ∀ Z, ‖Z‖ ≤ 1/2 →
        ∃ A A' : Channel T T, A.map = MatrixMap.ofKraus (kraus C p Z) ∧
          A'.map = MatrixMap.ofKraus (tilted C p Z) ∧
          Realizes c A (W Z) ∧ Subrealizes c A' (rescaled M p (W Z)) ∧
          ((∀ e : Color, (∑ j, mass (a C (rescaled M p (W Z)) e j)) ≤ 8) →
            PhysicalProperties C (W Z) Z M N p) := by
  have h₁ : p ≤ 1 := by linarith
  obtain ⟨G,hG⟩ := expansion C hp.le h₁ c
  refine ⟨archive G,record G,record_factorized C G,?_⟩
  intro Z hz
  let A := channel (T := T) _ (Physical.normalized C hp.le h₁ hz)
  let A' := channel (T := T) _ (boosted_normalized C hp.le hp'
    (by norm_num : (1:ℝ) ≤ 2) le_rfl hz)
  exact ⟨A,A',rfl,congrArg MatrixMap.ofKraus (boosted_two C p Z),
    hG.realizes Z A rfl,hG.subrealizes Z 2 A' rfl,properties hG hp.le hp' hm hz⟩

end QuantumSwitch.Accuracy.Allocation.Factorial
