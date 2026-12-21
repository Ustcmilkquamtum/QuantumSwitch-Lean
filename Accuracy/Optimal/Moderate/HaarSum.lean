import Accuracy.Optimal.Moderate.HaarEntry

/-! # Summing the output-frame identities -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} [NeZero k] {p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {C : Protocol k n} {M : Machine k n}


open MeasureTheory

namespace Trial

variable (T : Trial M)

def sink (X Y : Finset (Fin n)) (u v : State C) : ℂ :=
  ∑ r, overlap (T.inject C u) (T.withAnswer C X Y r v)

def sumWork (C : Protocol k n) (p : ℝ) (A B : Location k n) (b : Bit) : ℂ :=
  ∑ r, T.workAt C p A B b 0 1 r

theorem sum_integral (C : Protocol k n) (p : ℝ) (A B : Location k n) (b : Bit) :
    Integrable (fun W => T.sumWork C p A (B.frame W) b) unitaryHaarMeasure ∧
      (∫ W, T.sumWork C p A (B.frame W) b ∂unitaryHaarMeasure) = 0 := by
  have h (r : Pair k) := T.work_integral C p A B b (show (0 : Bit) ≠ 1 by decide) r
  unfold sumWork
  refine ⟨integrable_finsetSum _ fun r _ => (h r).1,?_⟩
  rw [integral_finsetSum _ (fun r _ => (h r).1)]
  exact Finset.sum_eq_zero fun r _ => (h r).2

theorem work_total (C : Protocol k n) (p : ℝ) (A B : Location k n) (b : Bit) :
    T.sumWork C p A B b +
      T.sink A.slots B.slots (compress C b B.V 0 (full C p A B b 0))
        (compress C b B.V 1 (full C p A B b 1)) =
      overlap (T.inject C (keep C b B.V 0 (full C p A B b 0)))
        (T.evaluateD A.slots B.slots (fullD C p A B b 1 0 1)) -
      overlap (T.evaluateD A.slots B.slots (fullD C p A B b 0 1 0))
        (T.inject C (keep C b B.V 0 (full C p A B b 1))) := by
  simp only [sumWork,sink,T.work_entry,Finset.sum_sub_distrib,sub_add_cancel,
    evaluateD,overlap_sum_left,overlap_sum_right]
  refine congrArg₂ (· - ·) rfl ?_
  exact (Equiv.prodComm _ _).sum_comp fun q =>
    overlap (T.probe C A.slots B.slots q (fullD C p A B b 0 1 0 q))
      (T.inject C (keep C b B.V 0 (full C p A B b 1)))

theorem timing_transfer {b : Bit} (he : ∀ c, weight (error C b B.V c (full C p A B b c)) ≤ 2*ε)
    (ht : ∀ i j c d, overlap (T.inject C (full C p A B b i))
        (T.evaluateD A.slots B.slots (fullD C p A B b j c d)) = 0 ∧
      weight (T.evaluateD A.slots B.slots (fullD C p A B b j c d)) ≤ T.timingCost) :
    ‖T.sumWork C p A B b +
      T.sink A.slots B.slots (compress C b B.V 0 (full C p A B b 0))
        (compress C b B.V 1 (full C p A B b 1))‖ ≤
      2 * Real.sqrt (2*ε) * Real.sqrt T.timingCost := by
  rw [T.work_total]
  have hl := he 0
  have hr := (wrong_keep b B.V (show (0 : Bit) ≠ 1 by decide) (full C p A B b 1)).trans (he 1)
  rw [← Flow.purify_weight M C T.D] at hl hr
  have h₁ := overlap_le hl (ht 0 1 0 1).2
  have h₂ := overlap_le (ht 1 0 1 0).2 hr
  change ‖overlap (T.inject C (error C b B.V 0 (full C p A B b 0))) _‖ ≤ _ at h₁
  rw [error,map_sub,overlap_sub_left,(ht 0 1 0 1).1,zero_sub,norm_neg] at h₁
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  exact le_of_eq (by ring)

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
