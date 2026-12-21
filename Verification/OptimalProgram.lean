import Accuracy.Optimal.Precision.Program.Result
import Verification.Audit

/-! # From the ordinary Bell bound to the projected early U terms in Draft 3 -/

open QIT MeasureTheory QuantumSwitch QuantumSwitch.Accuracy
open Lower Lower.Frame Optimal Optimal.Precision
open Moments Transcript World PhysicalPlan

set_option synthInstance.maxSize 32768

example {K : ℕ} [NeZero K] {c B : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) (hB : 1 ≤ B) :
    ∀ H : ℝ, 1 ≤ H → ∃ D : ℝ, 1 ≤ D ∧ ∃ k₀ : ℕ,
      ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → Real.sqrt k ≤ load q k →
      ∀ (S : Setting k K q (radius k q c)), S.c = c → S.B = B →
      Prior.Allowed S.O (price q k) S.G →
      ∀ (C : Circuit k K (2*q)) (a : Tag K),
        (∀ (p : Trial K) (F : Frames k K),
          (∑ s, testReal (S.refA C a s) (S.state C a F p)) ≤ H*k*load q k) →
        ∀ (p : Trial K) (i j : Bit), i ≠ j →
          (∫ w, weight (∑ s, S.firstClipped C a (frames w) i j
            (S.state C a (frames w) p) s) ∂World.law k K) ≤ D*load q k^3 :=
  program_price hc hc' hB

example {k K q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (p : Trial K) (i j : Bit) (hij : i ≠ j) :
    Integrable (fun w => weight (∑ s, S.firstClipped C a (frames w) i j
      (S.state C a (frames w) p) s)) (World.law k K) :=
  S.program_integrable C a p i j hij

run_cmd do
  for n in [``Program.cell_lower,``Program.same_loss,``Program.origin,
    ``Program.submit_target,``Program.routeA_budget,``Program.routeB_budget,
    ``Program.gram_shift,``Program.fresh_pull,``Program.rebate,
    ``Program.core_bound,``Program.box_bound,``Program.step_B,
    ``Program.secondCall_le,``Program.rollout_bound,``Program.test_back,
    ``Program.cost_through,``Program.raw_trace,``Program.raw_cut,
    ``Program.insert_iso,``Program.clip_matrix,``Program.reference_le,
    ``Program.witness_bound,``Program.poly_witness,``Program.transport_mid,
    ``Program.motion_actual,``Program.change_output,``Program.row_eq,
    ``Program.carry,``Program.ref_cost,``Program.first_weight,
    ``Shared.program_derivative_row,``Program.shifted_mean,``Program.averaged,
    ``Program.marked_mean,``Program.last_sum,``Program.total,
    ``Program.tail,``Program.price,``Setting.program_integrable,``program_price] do
    Verification.checkTheorem n
