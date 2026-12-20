import Accuracy.Allocation.Theorem
import Verification.Audit

/-!
# Accuracy note, Draft 2, Section S3.2

The unrestricted product bound and its two allocation consequences.
Only the simulation promise, dimensions and scalar ranges occur in
the product bound. The two derivations of the physical moment bounds
use the same comparison tests.
-/

open QuantumSwitch QuantumSwitch.Accuracy QuantumSwitch.Accuracy.Allocation

example :
    ∃ b : ℝ, 0 < b ∧ ∀ T : Register, 2 ≤ Fintype.card T →
      ∀ {M N : ℕ} {ε : ℝ} (c : SwitchCircuit T M N), c.Simulates ε → 0 ≤ ε → ε ≤ 1/4 →
        b * (Fintype.card T:ℝ)^2 ≤ (M:ℝ)*N*Real.sqrt ε :=
  Allocation.allocation

example (C : ℝ) (hc : 0 < C) :
    ∃ b : ℝ, 0 < b ∧ ∀ T : Register, 2 ≤ Fintype.card T →
      ∀ {M N : ℕ} {ε : ℝ} (c : SwitchCircuit T M N), c.Simulates ε → 0 < ε → ε ≤ 1/4 →
        min (M:ℝ) N ≤ C →
        b * (Fintype.card T:ℝ)^2 / Real.sqrt ε ≤ ((M + N:ℕ):ℝ) :=
  Allocation.bounded C hc

example (C : ℝ) (hc : 0 < C) :
    ∃ b : ℝ, 0 < b ∧ ∀ T : Register, 2 ≤ Fintype.card T →
      ∀ {M N : ℕ} {ε : ℝ} (c : SwitchCircuit T M N), c.Simulates ε → 0 < ε → ε ≤ 1/4 →
        ((M + N:ℕ):ℝ) ≤ C * (Fintype.card T:ℝ)^2 / ε^(1/3 : ℝ) →
        b / ε^(1/6:ℝ) ≤ min (M:ℝ) N :=
  Allocation.minimum_queries C hc

run_cmd do
  for n in [``Endpoint.markov,``marked_bound,``Γ_lower,``L_square,``L_inv_bound,
    ``Physical.positive_selection,``Physical.Expansion.realizes,``Physical.Expansion.subrealizes,
    ``Physical.late_identity,``Physical.cut_identity,``Physical.physical,``Factorial.physical,
    ``Test.selection,``Test.tilted_data,``Test.response_estimate,``Test.tests,
    ``experiments,``experiments_tilted,``raw_triple,``component_triple,``component_sq,
    ``cross_order,``gram_bound,``bank_bound,``over_bound,``pair_change,``weighted_change,
    ``raw_jet,``raw_smooth,``raw_dual,``transfer,``response_ibp,``late_bound,``early_transfer,
    ``Cap.exists_test,``Cap.cap,``over_prefix,``PrefixTest.early_le,``PrefixTest.atCut_small,
    ``prediction_loss,``PrefixTest.cut,``PrefixTest.loss,``tilted_moments,``cap_sum,
    ``PrefixTest.data_bound,``total_control,``Allocation.close,``obstruction,``allocation_weight,
    ``k_large,``sector_lower,``dim_le_sector,``combine,``Allocation.exchange,``by_order,
    ``Allocation.ordered,``product_of,``Allocation.allocation,``Allocation.bounded,
    ``Allocation.minimum_queries,``Allocation.excludes_blocks] do
    Verification.checkTheorem n
