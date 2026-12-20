import Accuracy.Allocation.Physical.Positive
import Accuracy.Allocation.Physical.Factored
import Accuracy.Allocation.Physical.Replace
import Accuracy.Allocation.Physical.Late
import Accuracy.Allocation.Physical.Moments

/-!
# The physical input to the query allocation argument

The same paths work for all overlaps Z. The tilted test uses a subset
of the Kraus outcomes of an actual channel. No estimate of the simulator
or its error enters the construction.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Score
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem physical {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {T : Register} {M N : ℕ} {p : ℝ} (C : Layout I T) (c : SwitchCircuit T M N)
    (hp : 0 < p) (hp' : p ≤ 1/4) (hm : (M:ℝ)*p ≤ dim I) :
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
  let A := channel (T := T) _ (normalized C hp.le h₁ hz)
  let A' := channel (T := T) _ (boosted_normalized C hp.le hp'
    (by norm_num : (1:ℝ) ≤ 2) le_rfl hz)
  refine ⟨A,A',rfl,congrArg MatrixMap.ofKraus (boosted_two C p Z),
    hG.realizes Z A rfl,hG.subrealizes Z 2 A' rfl,?_⟩
  intro ht
  obtain ⟨D,hD⟩ := hG.small hp.le hp' hz
  exact ⟨moment_opened C hp.le hp' hm hD, moment_inserted C hp.le hp' hm hD,
    moment_replaced C hp.le hp' hm hD, late_identity C G hG.valid hz,
    cut_identity C G hG.valid hz, fun e => sum_tilt C _ hp.le hp' e (ht e)⟩

end QuantumSwitch.Accuracy.Allocation.Physical
