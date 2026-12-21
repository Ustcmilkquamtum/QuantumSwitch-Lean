import Accuracy.Optimal.Precision.Bill

/-! # Gram tables with some indices retained in the squared norm -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

theorem retained_squares (M : J → I → Matrix Y X ℂ) (u : I → X → ℂ) :
    (∑ j, weight (∑ i, M j i *ᵥ u i)) =
      ∑ i, ∑ r, (overlap (u i) ((∑ j, (M j i)ᴴ * M j r) *ᵥ u r)).re := by
  simp only [weight_many,Matrix.sum_mulVec,overlap_sum_right,Complex.re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem price_diagonal (M : J → Pair k → Matrix Y X ℂ)
    (L : Fin k → Fin k → CMatrix X)
    (h : ∀ i j b n, (∑ l, (M l (i,j))ᴴ * M l (b,n)) =
      if i = b then (k:ℂ) • L j n else 0) (u : Pair k → X → ℂ) :
    (∑ l, weight (∑ m, M l m *ᵥ u m)) = k * testPair L u := by
  rw [retained_squares]
  simp only [Fintype.sum_prod_type,h,testPair,testLine,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [ite_eq_left rfl,Matrix.smul_mulVec,overlap_smul_right]
    simp
  · intro b _ hb
    simp only [ite_eq_right (Ne.symm hb),Matrix.zero_mulVec,overlap_zero_right,Complex.zero_re,
      Finset.sum_const_zero]

theorem price_fixed (M : J → Pair k → Matrix Y X ℂ)
    (L : Fin k → Fin k → CMatrix X)
    (h : ∀ i j b n, (∑ l, (M l (i,j))ᴴ * M l (b,n)) =
      if i = b then (k:ℂ) • L j n else 0) (u : X → ℂ) :
    (∑ l, weight (∑ m, M l m *ᵥ u)) = (k:ℝ)^2 * testReal (∑ y, ∑ z, L y z) u := by
  rw [price_diagonal M L h (fun _ => u)]
  simp only [testPair,testLine,testReal,Matrix.sum_mulVec,overlap_sum_right,Complex.re_sum,
     Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_two,mul_assoc]

theorem weighted_sum (a : ℂ) (M : J → Matrix Y X ℂ) (u : X → ℂ) :
    (∑ j, weight ((a • M j) *ᵥ u)) =
      ‖a‖^2 * testReal (∑ j, (M j)ᴴ * M j) u := by
  simp only [Matrix.smul_mulVec,weight_scale,testReal_sum,Finset.mul_sum,← weight_form]

theorem weighted_rows (a b : ℂ) (M : J → I → Matrix Y X ℂ) (u : I → X → ℂ) :
    (∑ l, weight (a • ∑ m, (b • M l m) *ᵥ u m)) =
      ‖a‖^2 * (‖b‖^2 * ∑ l, weight (∑ m, M l m *ᵥ u m)) := by
  simp only [Matrix.smul_mulVec,← Finset.smul_sum,weight_scale,Finset.mul_sum]

end QuantumSwitch.Accuracy.Optimal.Precision
