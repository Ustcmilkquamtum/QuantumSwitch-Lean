import Accuracy.Optimal.Program.Guard

/-! # Every nonzero history spends at most its available slots -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Precision
variable {k R n : ℕ} [NeZero k] {ρ : ℝ} {F : CMatrix (Data k)}

theorem Step.guard {a b : Functional k R} (h : Step k R ρ F a b) (n : ℕ) :
    0 ≤ a (excess k R n) ∧ (a (excess k R n) = 0 → b (excess k R (n+1)) = 0) := by
  induction h with
  | empty => exact ⟨le_rfl,fun _ => rfl⟩
  | skip H x =>
    exact detect x (H := H) (R := R) (n := n) (fun h => excess_here h)
      (fun h => by simp [excess,h]) (fun h => excess_here (later h))
  | raw H j x =>
    apply detect x (H := H) (R := R) (n := n)
    · intro hc; simp [excess_here hc]
    · intro hc; simp [excess,hc]
    exact fun h => next_free h j
  | call H x =>
    apply detect x (H := H) (R := R) (n := n)
    · intro hc; simp [ordinary,excess_here hc]
    · intro hc; simp [ordinary,excess,hc]
    exact fun h => eligible_free h
  | join _ _ ih jh =>
    simp only [Pi.add_apply]
    refine ⟨add_nonneg ih.1 jh.1, fun h => ?_⟩
    obtain ⟨ha,hb⟩ := (add_eq_zero_iff_of_nonneg ih.1 jh.1).mp h
    rw [ih.2 ha,jh.2 hb,add_zero]

theorem Reach.guard {a : Functional k R} (h : Reach k R ρ F n a) : a (excess k R n) = 0 := by
  induction h with
  | start I y hy => simp [excess_here (Bank.origin_charge k 0 R),energy]
  | next _ t ih => exact (t.guard _).2 ih

end QuantumSwitch.Accuracy.Optimal.Program
