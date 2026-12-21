import Accuracy.Optimal.Precision.LocalPrices

/-! # Real forms and their positive-test extensions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem overlap_apply (M : Matrix Y X ℂ) (u : X → ℂ) (v : Y → ℂ) :
    overlap (M *ᵥ u) v = overlap u (Mᴴ *ᵥ v) := by
  rw [adjoint_pair Mᴴ,Matrix.conjTranspose_conjTranspose]

theorem weight_real (u : X → ℂ) : (overlap u u).re = weight u := by
  rw [overlap_self,Complex.ofReal_re]

theorem weight_form (M : Matrix Y X ℂ) (u : X → ℂ) :
    weight (M *ᵥ u) = testReal (Mᴴ * M) u := by
  rw [testReal,← weight_real,overlap_apply,Matrix.mulVec_mulVec]

omit [Fintype I] in
theorem weight_many (D : Finset I) (M : I → Matrix Y X ℂ) (u : I → X → ℂ) :
    weight (∑ i ∈ D, M i *ᵥ u i) =
      ∑ i ∈ D, ∑ j ∈ D, (overlap (u i) (((M i)ᴴ * M j) *ᵥ u j)).re := by
  rw [← weight_real,overlap_sum_left]
  simp only [overlap_sum_right,overlap_apply,Matrix.mulVec_mulVec,Complex.re_sum]

omit [Fintype I] in
theorem testReal_sum (D : Finset I) (M : I → CMatrix X) (u : X → ℂ) :
    testReal (∑ i ∈ D, M i) u = ∑ i ∈ D, testReal (M i) u := by
  simp only [testReal,Matrix.sum_mulVec,overlap_sum_right,Complex.re_sum]

theorem testReal_scale (z : ℝ) (M : CMatrix X) (u : X → ℂ) :
    testReal (z • M) u = z * testReal M u := by
  rw [show z • M = (z:ℂ) • M by ext x y; simp]
  rw [testReal,testReal,Matrix.smul_mulVec,overlap_smul_right,Complex.re_ofReal_mul]

theorem testReal_gram (M : I → Matrix Y X ℂ) (u : X → ℂ) :
    testReal (∑ i, ∑ j, (M i)ᴴ * M j) u = weight (∑ i, M i *ᵥ u) := by
  rw [weight_many _ M (fun _ => u)]
  simp only [testReal,Matrix.sum_mulVec,overlap_sum_right,Complex.re_sum]

theorem testReal_bound [DecidableEq X] {A : CMatrix X} (h : Aᴴ = A)
    (h' : A*A = A) (u : X → ℂ) : testReal A u ≤ weight u := by
  have ht := Bound.projection A h h' u
  rw [weight_form,h,h',one_mul] at ht
  exact ht

theorem testLine_gram (M : Fin k → Matrix Y X ℂ)
    {L : Fin k → Fin k → CMatrix X} (h : ∀ i j, (M i)ᴴ * M j = L i j) (u : Fin k → X → ℂ) :
    testLine L u = weight (∑ i, M i *ᵥ u i) := by
  rw [weight_many]
  simp only [h,testLine]

omit [Fintype I] in
theorem testLine_sum (D : Finset I) (L : I → Fin k → Fin k → CMatrix X)
    (v : Fin k → X → ℂ) :
    testLine (fun y z => ∑ i ∈ D, L i y z) v = ∑ i ∈ D, testLine (L i) v := by
  simp only [testLine,Matrix.sum_mulVec,overlap_sum_right,Complex.re_sum]
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem bill_double {A : Fin k → Fin k → CMatrix X}
    (h : ∀ v, 0 ≤ testLine A v) (v w : Fin k → X → ℂ) :
    testLine A (v-w) ≤ 2 * (testLine A v + testLine A w) := by
  have ha := h (v+w)
  have he : testLine A (v-w) + testLine A (v+w) = 2*(testLine A v + testLine A w) := by
    unfold testLine
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Pi.sub_apply,Pi.add_apply,Matrix.mulVec_sub,Matrix.mulVec_add,
      overlap_sub_left,overlap_add_left,overlap_sub_right,overlap_add_right,Complex.add_re,
      Complex.sub_re]
    ring
  linarith

theorem testReal_double {M : CMatrix X} (h : ∀ v, 0 ≤ testReal M v) (u v : X → ℂ) :
    testReal M (u-v) ≤ 2*(testReal M u + testReal M v) := by
  have ha := h (u+v)
  simp only [testReal,Matrix.mulVec_sub,Matrix.mulVec_add,overlap_sub_left,overlap_add_left,
    overlap_sub_right,overlap_add_right,Complex.add_re,Complex.sub_re] at ha ⊢
  linarith

end QuantumSwitch.Accuracy.Optimal.Precision
