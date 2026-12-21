import Accuracy.Optimal.Shared.Calibration.CompactSelector
import Accuracy.Optimal.Shared.Calibration.SelectionGraph

/-!
# Borel calibration after choosing the rotations

The same measurable function produces the matrices and scalars for every
admissible tuple of cuts. It is defined on the entire ambient matrix space.
-/

open Matrix QIT MeasureTheory TopologicalSpace Filter
open scoped Topology Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower Lower.Frame

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 650000

theorem select_code {k n : ℕ} [NeZero n] {O : Orient (Pair k) n} {c B : ℝ}
    (h : CalibrationCode O c B) (hb : 0 ≤ B) :
    ∃ f : Cuts k n → Witness k n, Measurable f ∧ ∀ P, Admissible c P →
      Calibrated O P.1 P.2 (f P).1 (f P).2 B := by
  let X := Cuts k n
  let Y := Choices k n B
  let _ : ProperSpace (Witness k n) := FiniteDimensional.proper ℂ _
  let _ : CompactSpace (Choices k n B) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Witness k n) B)
  let _ : Nonempty (Choices k n B) := ⟨⟨0,Metric.mem_closedBall.mpr (by simpa using hb)⟩⟩
  let R (P : X) (w : Y) := Calibrated O P.1 P.2 w.val.1 w.val.2 B
  have hc : IsClosed {p : X × Y | R p.1 p.2} :=
    calibrated_closed O B (fun p : X × Y => p.1) (fun p => p.2.val)
      continuous_fst (continuous_subtype_val.comp continuous_snd)
  obtain ⟨f,hf,hg⟩ := Selection.select_some R hc
  refine ⟨fun p => (f p).val,measurable_subtype_coe.comp hf,?_⟩
  intro P hP
  obtain ⟨C,t,ht⟩ := h.2 P.1 P.2 hP.1 hP.2
  exact hg P ⟨⟨(C,t),witness_mem (P:=P) ht hb⟩,ht⟩

theorem eight_measurable :
    ∃ c B : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 1 ≤ B ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ O : Orient (Pair k) 8, O 0 = 1 ∧
      ∃ f : Cuts k 8 → Witness k 8, Measurable f ∧ ∀ P, Admissible c P →
        Calibrated O P.1 P.2 (f P).1 (f P).2 B := by
  obtain ⟨c,B,hc,hc',hb,k₀,hk⟩ := eight
  refine ⟨c,B,hc,hc',hb,k₀,?_⟩
  intro k hk'
  obtain ⟨O,hO⟩ := hk k hk'
  exact ⟨O,hO.1,select_code hO (zero_le_one.trans hb)⟩

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
