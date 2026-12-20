import Paper.Lower.Coherent.Projection

/-!
# The diagonal terms and the orientation of the reverse order test
-/

namespace QuantumSwitch.Paper.Lower.Coherent

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Young
open QuantumSwitch.Young.Bell
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

variable {X : Type} [Fintype X] {τ : ℝ}

theorem young (u v : X → ℂ) (hτ : 0 < τ) :
    ‖overlap u v‖ ≤ τ / 2 * weight u + τ⁻¹ / 2 * weight v := by
  have hu := weight_nonneg u
  have hv := weight_nonneg v
  have he : τ * weight u * (τ⁻¹ * weight v) = weight u * weight v := by
    field_simp
  apply le_of_sq_le_sq _ (by positivity)
  refine (overlap_sq u v).trans ?_
  rw [← he]
  nlinarith only [sq_nonneg (τ * weight u - τ⁻¹ * weight v)]

theorem oriented {N : ℕ} {p t : Fin N} (hpt : p ≠ t)
    (u v : X → ℂ) (hτ : 0 < τ) :
    ‖overlap u v‖ ≤ τ / 2 * (weight u + weight v) +
      τ⁻¹ / 2 * ((if p < t then weight u else 0) + (if t < p then weight v else 0)) := by
  have hu := mul_nonneg (show 0 ≤ τ/2 by positivity) (weight_nonneg u)
  have hv := mul_nonneg (show 0 ≤ τ/2 by positivity) (weight_nonneg v)
  rcases lt_or_gt_of_ne hpt with h | h
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le),add_zero,overlap_flip v u,
      RCLike.norm_conj]
    linarith only [young v u hτ,hu]
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le),zero_add]
    linarith only [young u v hτ,hv]

namespace Lists

variable {N m n : ℕ} {E K : Type} [Fintype E] [Fintype K]
  (L : Lists N (m+1) (n+1)) (h g : PairFamily N E K)

/-- Here h is the branch claiming B before A, g claims A before B. -/
def penalty :=
  ∑ p, ∑ t, ((if L.left p < L.right t then weight (h (L.left p) (L.right t)) else 0) +
    (if L.right t < L.left p then weight (g (L.left p) (L.right t)) else 0))

theorem penalty_nonneg : 0 ≤ L.penalty h g := by
  apply Finset.sum_nonneg
  intro p _
  apply Finset.sum_nonneg
  intro t _
  split_ifs <;> exact add_nonneg (by first | exact weight_nonneg _ | exact le_rfl)
    (by first | exact weight_nonneg _ | exact le_rfl)

theorem total_nonneg : 0 ≤ L.total h :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => weight_nonneg _

theorem diagonal (hτ : 0 < τ) :
    ‖L.same h g‖ ≤ τ / 2 * (L.total h + L.total g) + τ⁻¹ / 2 * L.penalty h g := by
  rw [same,total,total,penalty]
  simp only [← Finset.sum_add_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  exact oriented (L.sep p t) _ _ hτ

end Lists

end

end QuantumSwitch.Paper.Lower.Coherent
