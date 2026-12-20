import Accuracy.Score.Lower
import Verification.Audit

/-!
# Accuracy note, Draft 2, Section S2.1

Checks the score obstruction for homogeneous purified histories. The model here
uses explicit finite failure coefficients and the three physical estimates.
Instantiations by actual switch circuits are separate statements.
-/

open QuantumSwitch.Accuracy.Score

example {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {w c ε : ℝ} {n : ℕ} (D : Family I) (A : D.J → Type) [∀ j, Fintype (A j)]
    (hk : 2 ≤ Fintype.card I) (hw : 1/3 ≤ w) (hw' : w ≤ 1)
    (hε : 0 < ε) (he : ε ≤ threshold c) (hq : ∀ j, D.q j ≤ n)
    (h : ∀ p, 0 < p → p ≤ 1/8 → ∀ K L, Test p K L →
      ∃ V, D.Hypotheses A K L w c ε p n V) :
    rate c * (Fintype.card I : ℝ)^2 / Real.sqrt ε ≤ (n : ℝ) :=
  lower D A hk hw hw' hε he ⟨hq,h⟩

run_cmd do
  for n in [``QuantumSwitch.Accuracy.Score.compare,``target_score,``gram_block,
    ``marginal_mean,``kernel_bound,``meanResponse_bound,``bell_transfer,
    ``low_bell_bound,``high_mixed,``lost,``Family.Hypotheses.approx,
    ``Family.Approx.projected_error,``Family.score_obstruction,
    ``Parameters.obstruction,``rate_pos,``threshold_pos,``padded_lower,``lower] do
    Verification.checkTheorem n
