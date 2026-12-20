import Accuracy.TwoSidedCorrection.Theorem
import Verification.Audit

/-!
# Accuracy note, Draft 2, Theorem S4.1

The statement test below checks the uniform quantifiers and the fixed
order of all named calls. The audit includes the port resource, physical
operating gates, common amplitude and channel equality.
-/

open QuantumSwitch
open QuantumSwitch.Accuracy.TwoSided

example :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ T : Register, 2 ≤ Fintype.card T → ∀ L : ℕ, L₀ ≤ L →
        ∃ m n : ℕ, ((m + (n + (n+1)) : ℕ) : ℝ) ≤ C * (Fintype.card T : ℝ)^2 * L ∧
          ∃ c : SwitchCircuit T m (n + (n+1)), ThreeBlocks m n (n+1) c ∧
            c.Simulates (C * (L : ℝ)⁻¹ ^ 3) := two_sided

example (T : Register) (hd : 2 ≤ Fintype.card T) (ε : ℝ) (hε : 0 < ε) (he : ε ≤ 1/4) :
    ∃ q : ℕ, Q T ε = (q : ℕ∞) ∧ (q : ℝ) ≤
      uniformConstant * (Fintype.card T : ℝ)^2 / ε ^ (1/3 : ℝ) := Q_bound T hd hε he

run_cmd do
  for n in [``port_resource,``Program.fixedAmplitude_bound,``Routing.common_bound,
    ``joint_error_withRef,``Routing.projected_bound,``Setup.fixed_bound,
    ``Program.early_natural,``Program.encoded_sample,``Routing.aligned_kraus,
    ``Routing.process_product,``Routing.batch_bound,``Follows.inventory,
    ``query_order,``fixed_length,``two_sided,``uniform,``Q_bound] do
    Verification.checkTheorem n
