import Accuracy.Optimal.Precision.Bill

/-!
# Extending a partial square inside a local positive test

A change omitted at the moving endpoint is charged separately. No
projection onto a future outcome enters either part of the estimate.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

namespace Filtration

variable {X : Type} [Fintype X] {F : Filtration X} {t : ℕ}
  {v w : X → ℂ} {A : CMatrix X}

theorem past_mixed (h : F.Local t A) (hv : F.Past t v) (hw : F.Future t w) :
    overlap v (A *ᵥ w) = 0 :=
  hv.orthogonal (h.future le_rfl hw)

theorem mixed_past (h : F.Local t A) (hv : F.Past t v) (hw : F.Future t w) :
    overlap w (A *ᵥ v) = 0 := by
  rw [overlap_flip,(h.past le_rfl hv).orthogonal hw,map_zero]

theorem extend_ref (h : F.Local t A) (ha : ∀ x, 0 ≤ testReal A x)
    (hv : F.Past t v) (hw : F.Future t (w-v)) : testReal A v ≤ testReal A w := by
  have he : testReal A w = testReal A v + testReal A (w-v) := by
    conv => lhs; rw [show w = v + (w-v) by abel]
    simp only [testReal,Matrix.mulVec_add,overlap_add_left,overlap_add_right,
      past_mixed h hv hw,mixed_past h hv hw,add_zero,zero_add,Complex.add_re]
  rw [he]
  exact le_add_of_nonneg_right (ha _)

variable {L : Fin k → Fin k → CMatrix X}

theorem extend_line (h : ∀ i j, F.Local t (L i j)) (ha : ∀ u, 0 ≤ testLine L u)
    {x y : Fin k → X → ℂ} (hx : ∀ i, F.Past t (x i)) (hy : ∀ i, F.Future t (y i - x i)) :
    testLine L x ≤ testLine L y := by
  have he : testLine L y = testLine L x + testLine L (y-x) := by
    conv => lhs; rw [show y = x + (y-x) by abel]
    have h₁ (i j) := past_mixed (h i j) (hx i) (hy j)
    have h₂ (i j) := mixed_past (h i j) (hx j) (hy i)
    simp only [testLine,Pi.add_apply,Pi.sub_apply,Matrix.mulVec_add,overlap_add_left,
      overlap_add_right,h₁,h₂,
      add_zero,zero_add,Complex.add_re,Finset.sum_add_distrib]
  rw [he]
  exact le_add_of_nonneg_right (ha _)

theorem skip_line (h : ∀ i j, F.Local t (L i j)) (ha : ∀ u, 0 ≤ testLine L u)
    {x y m : Fin k → X → ℂ} (hx : ∀ i, F.Past t (x i))
    (hy : ∀ i, F.Future t (y i - m i - x i)) :
    testLine L x ≤ 2 * (testLine L y + testLine L m) :=
  (extend_line h ha (y := y-m) hx hy).trans (bill_double ha _ _)

theorem skip_ref (h : F.Local t A) (ha : ∀ x, 0 ≤ testReal A x)
    {m : X → ℂ} (hv : F.Past t v) (hw : F.Future t (w-m-v)) :
    testReal A v ≤ 2 * (testReal A w + testReal A m) :=
  (extend_ref h ha hv hw).trans (testReal_double ha _ _)

theorem extend_pair (h : ∀ i j, F.Local t (L i j)) (ha : ∀ u, 0 ≤ testLine L u)
    {x y : Pair k → X → ℂ} (hx : ∀ i, F.Past t (x i)) (hy : ∀ i, F.Future t (y i - x i)) :
    testPair L x ≤ testPair L y :=
  Finset.sum_le_sum fun _ _ => extend_line h ha (fun _ => hx _) (fun _ => hy _)

theorem skip_pair (h : ∀ i j, F.Local t (L i j)) (ha : ∀ u, 0 ≤ testLine L u)
    {x y m : Pair k → X → ℂ} (hx : ∀ i, F.Past t (x i))
    (hy : ∀ i, F.Future t (y i - m i - x i)) :
    testPair L x ≤ 2 * (testPair L y + testPair L m) := by
  rw [testPair,testPair,testPair,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => skip_line h ha (fun _ => hx _) (fun _ => hy _)

end Filtration

end QuantumSwitch.Accuracy.Optimal.Precision
