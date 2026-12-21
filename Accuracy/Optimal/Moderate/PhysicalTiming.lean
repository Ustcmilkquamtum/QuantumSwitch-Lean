import Accuracy.Optimal.Moderate.FullD

/-! # Pointwise derivative estimate for the alternating simulation -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} [NeZero k] {p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {C : Protocol k n} {M : Machine k n}

namespace Trial

open Flow

theorem timing_full {T : Trial M} (h : T.place = Placing.regular hp hu A B)
    (hAB : Disjoint A.slots B.slots) (C : Protocol k n) (b i j c d : Bit) :
    overlap (purify M C T.D (full C p A B b i))
        (T.evaluateD A.slots B.slots (fullD C p A B b j c d)) = 0 ∧
      weight (T.evaluateD A.slots B.slots (fullD C p A B b j c d)) ≤ T.timingCost := by
  have he : fullD C p A B b j c d = fun r => ∑ s ∈ B.slots, T.varied C b j c d s r :=
    funext (T.fullD_eq h C b j c d)
  have hg : full C p A B b i = T.place.input C b i := by
    rw [h,Placing.regular_input]
  rw [he,T.evaluateD_eq,hg]
  exact T.timing hAB (T.source C b j) (T.source C b i) (fun s _ => T.change C b j c d s)

end Trial

namespace Thresholds

def actual (R : Thresholds k) (t : Fin n) (hp : 0 ≤ p) (hu : p ≤ 1)
    (A B : Location k n) : Trial (R.instrument n) :=
  R.trial (Placing.regular hp hu A B) t

theorem timing_actual (R : Thresholds k) (t : Fin n) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hAB : Disjoint A.slots B.slots) (C : Protocol k n) (b i j c d : Bit) (V : Basis k) :
    let T := R.actual t hp hu A B
    overlap (Flow.purify (R.instrument n) C T.D (full C p A (B.frame V) b i))
        (T.evaluateD A.slots B.slots (fullD C p A (B.frame V) b j c d)) = 0 ∧
      weight (T.evaluateD A.slots B.slots (fullD C p A (B.frame V) b j c d)) ≤ T.timingCost :=
  Trial.timing_full (T := R.actual t hp hu A (B.frame V))
    (hp := hp) (hu := hu) (A := A) (B := B.frame V) rfl hAB C b i j c d

end Thresholds

end QuantumSwitch.Accuracy.Optimal.Moderate
