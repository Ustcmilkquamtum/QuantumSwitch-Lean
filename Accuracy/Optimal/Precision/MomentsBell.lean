import Accuracy.Optimal.Precision.ObserveGram
import Accuracy.Optimal.Precision.SourceBlocks

/-! # The same readout prices every input vector -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ} [NeZero k] [NeZero K]

open Shared Shared.ColumnSite
namespace Setting
variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

variable (J : Readout k (S.Rest C a))

theorem bill_observe (v : Fin k → S.Evidence C a → ℂ) :
    Moments.energy (S.addTape C a J.rays) (Function.uncurry v) =
      ∑ z, weight (S.observe C a J z *ᵥ ∑ y, conj (J.dir z y) • v y) := by
  rw [Readout.rays,addTape_sum,energy_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [chooseY_gram,← chooseY_apply,← energy_one,energy_pull,Matrix.mul_one]

theorem bill_le (b : Bit) (T : Finset (Fin q))
    (h : ∑ t ∈ T, Blank.test (S.showB C a) b t ≤ ((k:ℝ)^2 + T.card) • J.rays)
    (v : Fin k → Film k K (S.Evidence C a)) (w : World k K) :
    (∑ t ∈ T, ∑ y, ∑ z, (overlap (v y w)
      (Film.act (S.Bline C a b t y z) (v z) w)).re) ≤
      ((k:ℝ)^2+T.card)*∑ z, weight
        (Film.act (S.observe C a J z) (∑ y, conj (J.dir z y) • v y) w) := by
  have hh := energy_mono (S.addTape_mono C a h)
    (Function.uncurry (fun i => v i w))
  rw [S.bill_Bline,S.addTape_scale,energy_scalar,S.bill_observe] at hh
  simpa only [Film.act_at,ContinuousMap.sum_apply,ContinuousMap.smul_apply] using hh

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
