import Accuracy.Optimal.Moderate.Ordered

/-! # Pointwise reversal cost with a zero Haar-mean correction -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} [NeZero k] {p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {C : Protocol k n} {M : Machine k n}


open Thresholds
variable {R : Thresholds k} {b : Bit}

open MeasureTheory
namespace Limits

variable (H : Limits R n p)

def work (C : Protocol k n) (A B : Location k n) (b : Bit) :=
  (H.exam A B).sumWork C p A B b

theorem work_mean (C : Protocol k n) (A B : Location k n) (b : Bit) :
    MeasureTheory.Integrable (fun W => H.work C A (B.frame W) b) unitaryHaarMeasure ∧
      (∫ W, H.work C A (B.frame W) b ∂unitaryHaarMeasure) = 0 :=
  (H.exam A B).sum_integral C p A B b

theorem sink_limit (hc : GoodOrder C p ε A B b) :
    (H.work C A B b).re + ((H.exam A B).sink A.slots B.slots
      (readActive C p A B b 0) (readActive C p A B b 1)).re ≤
      2 * Real.sqrt (2*ε) * Real.sqrt (R.price n p) := by
  have ht := (H.exam A B).timing_transfer hc.err
    (fun i j c d => Trial.timing_full (T := H.exam A B)
      (hp := H.hp) (hu := H.hu) (A := A) (B := B) rfl hc.disjoint C b i j c d)
  exact (Complex.re_le_norm _).trans ht

theorem from_pass (hc : GoodOrder C p ε A B b) :
    let F := reversed A.slots B.slots
    let v := readActive C p A B b 0
    let D := (H.setup A B).D
    Ensemble.array (R.instrument n) D F v ≤ 16 *
      ((R.endScan C D).portion (R.pick n .pass) F v + 2 * failedCost k n H.g H.h H.rank (2*p)) := by
  classical
  dsimp only
  have hw := hc.upper 0
  rw [H.input_read] at hw ⊢
  refine (R.physical_surviving (H.setup A B) (Q_adjoint_bound b B.V 0) b 0 H.hh H.hg
    H.first H.second H.enough H.rank_pos H.count_ge H.count_rate (reversed A.slots B.slots)
    (fun _ _ h => h.2.2.ne')).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (H.failed_mono hw) (by norm_num))) (by norm_num)

theorem reverse_estimate (hc : GoodOrder C p ε A B b) :
    Ensemble.array (R.instrument n) (H.setup A B).D (reversed A.slots B.slots)
        (readActive C p A B b 0) + 32 * debit k * (H.work C A B b).re ≤ H.backwards ε := by
  have hp := R.pass_estimate (H.setup A B) H.time A.slots B.slots H.hh H.hg
    (H.good_pass hc 0) (H.good_pass hc 1) hc.copies
  have ht := mul_le_mul_of_nonneg_left (H.sink_limit hc) (debit_nonneg k)
  unfold exam at ht
  have hf := H.from_pass hc
  dsimp only at hf
  unfold backwards losses
  linarith only [hp,ht,hf]

end Limits

end QuantumSwitch.Accuracy.Optimal.Moderate
