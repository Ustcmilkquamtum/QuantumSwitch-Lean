import Accuracy.Optimal.Precision.PhysicalResult
import Accuracy.Optimal.Precision.Reduction
import Verification.Audit

/-!
# Audit of the large-budget physical comparison in Draft 3

The explicit signatures check the circuit reduction, the two channel
dilations and the physical cost proposition before the constants are
chosen uniformly in the problem dimension.
-/

open QIT QuantumSwitch QuantumSwitch.Accuracy
open Lower Lower.Frame Optimal Optimal.Precision
open Moments Transcript World PhysicalPlan

set_option synthInstance.maxSize 32768

example {d k K M N q : ℕ} [NeZero k] [NeZero K] {ε : ℝ}
    (hd : 8*K^2*k ≤ d) (hq : M + N ≤ q)
    (C : SwitchCircuit (.dim d) M N) (h : C.Simulates ε) :
    ∃ C' : Circuit k K (2*q), ∀ A B : Channel (Port k K) (Port k K),
      ∃ Φ : Channel (WireOut k K) (WireOut k K),
        Φ.map = C'.run (fun j => (Comb.alternating A B j).map) ∧
        CompleteBound Φ (qSwitch A B) ε :=
  Precision.schedule hd hq h

example {k K : ℕ} [NeZero k] [NeZero K]
    (G : Geometry k) (O : Angles k K) (F : Frames k K) :
    innerStep (T := Device k K) (boxA G O F) (boxA G O F) = 1 ∧
    innerStep (T := Device k K) (boxB F) (boxB F) = 1 :=
  ⟨boxA_iso G O F, boxB_iso F⟩

example (K : ℕ) [NeZero K] (B : ℝ) :
    ∀ H D R J W U G E L M N Y : ℝ,
      1 ≤ H → 1 ≤ D → 1 ≤ R → 1 ≤ J → 1 ≤ W → 1 ≤ U →
      1 ≤ G → 1 ≤ E → 1 ≤ L → 1 ≤ M → 1 ≤ N → 1 ≤ Y →
      ∃ A : ℝ, 1 ≤ A ∧
        ∀ {k q r : ℕ} [NeZero k] (S : Setting k K q r), S.B = B → S.Large →
        32*(Fintype.card (Tag K):ℝ)*‖fee K S.B‖ ≤ k →
        ∀ (C : Circuit k K (2*q)) (a : Tag K) (P Q V T : CMatrix (Tape k q)),
          S.Sector C a true 1 H P Q → S.Sector C a false 1 H V T →
          S.BLocal C a D → S.CoincidentLocal C a R → S.DefectLocal C a J →
          S.HasSignedRows C a W → S.HasRows C a U →
          S.HasProgram C a G → S.HeadRows C a (E * scale k q) →
          S.LinkRows C a L → S.HasFront C a V M → S.HasBack C a V N →
          S.HasInsertion C a Y →
          (S.capture C a).Costs S.G S.O a (S.paid C a 0 1) (S.mask C a)
            (A * ((load q k)^3 + k * (load q k)^2)) :=
  physical_costs K B

run_cmd do
  for n in [``Precision.schedule, ``boxA_iso, ``boxB_iso,
    ``ideal_AB, ``ideal_BA, ``Simulates.controls,
    ``Simulates.tags, ``Capture.emit_error, ``Setting.complete_A,
    ``Setting.complete_B, ``Pool.submit_complete, ``Bank.submit_complete,
    ``Bank.submit_le, ``calibration_average, ``Setting.emits,
    ``experiment_of_comb, ``Round.open_physical, ``Recording.capture_store,
    ``Setting.oneSignal_average, ``Setting.observed_signal, ``Prior.detected_coefficients,
    ``Prior.lower, ``detect, ``Setting.cost_contradiction,
    ``Capture.Costs.small, ``PhysicalPlan.close_iso, ``PhysicalPlan.at_A,
    ``PhysicalPlan.at_B, ``PhysicalPlan.marks_independent, ``PhysicalPlan.marks_flip,
    ``Setting.mask_adj, ``Setting.screen_proj, ``Setting.fixes_field,
    ``Setting.project_firstU, ``Setting.path_ab, ``Setting.path_ba,
    ``Setting.all_ab, ``Setting.all_ba, ``Setting.full_zero,
    ``Setting.full_remainder, ``RowNorm.scaled_sum, ``Setting.ordered_bounds,
    ``Setting.paired_cost, ``Setting.earlyB_cost, ``Setting.ab_screen,
    ``Setting.ab_cost, ``Setting.off_inserted, ``Setting.complete_split,
    ``Setting.off_future, ``Setting.complete_future, ``Setting.ref_preV,
    ``Setting.current_preV, ``Setting.prior_preV, ``Setting.earlyA_cost,
    ``Setting.ba_cost, ``physical_costs, ``sectors_of_tail,
    ``segments, ``Setting.ordinary_bell, ``Precision.reduce] do
    Verification.checkTheorem n
