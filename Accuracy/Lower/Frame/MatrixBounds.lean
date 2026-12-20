import Accuracy.Lower.Frame.Euclidean

/-!
# Tensor and reindexing rules for squared matrix-norm bounds
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  {a b : ℝ} {M : Matrix Y X ℂ}

theorem weight_conj (u : X → ℂ) : weight (fun i => conj (u i)) = weight u := by
  simp [weight]

theorem weight_reindex (f : Y ≃ X) (u : X → ℂ) :
    weight (fun i => u (f i)) = weight u :=
  f.sum_comp (fun i => ‖u i‖ ^ 2)

theorem weight_swap (u : X × Y → ℂ) : weight (fun p : Y × X => u p.swap) = weight u :=
  weight_reindex (Equiv.prodComm _ _) u

theorem weight_prod_right (v : X × Y → ℂ) :
    weight v = ∑ y, weight (fun x => v (x,y)) := by
  rw [← weight_swap v, weight_prod]
  rfl

namespace Bound

theorem conjugate (h : Bound a M) : Bound a (Matrix.of fun i j => conj (M i j)) := by
  intro v
  have he : (Matrix.of fun i j => conj (M i j)) *ᵥ v =
      fun i => conj ((M *ᵥ fun j => conj (v j)) i) := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  rw [he, weight_conj]
  simpa only [weight_conj] using h (fun i => conj (v i))

theorem transpose (h : Bound a M) (ha : 0 ≤ a) : Bound a Mᵀ := by
  have he : Mᵀ = Matrix.of fun i j => conj (Mᴴ i j) := by ext i j; simp
  rw [he]
  exact (h.adjoint ha).conjugate

theorem permute (h : Bound a M) (e : Z ≃ X) (f : W ≃ Y) :
    Bound a (Matrix.of fun i j => M (f i) (e j)) := by
  intro v
  let w x := v (e.symm x)
  have he : (Matrix.of fun i j => M (f i) (e j)) *ᵥ v = fun i => (M *ᵥ w) (f i) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    simpa [w] using e.sum_comp (fun j => M (f i) j * w j)
  rw [he, weight_reindex f]
  simpa only [w, weight_reindex e.symm] using h w

theorem scalar (h : Bound a M) (z : ℂ) : Bound (‖z‖^2 * a) (z • M) := by
  intro v
  rw [Matrix.smul_mulVec, weight_scale, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) (sq_nonneg _)

theorem tensor_left [DecidableEq Z] (h : Bound a M) :
    Bound a ((1 : CMatrix Z) ⊗ₖ M) := by
  intro v
  rw [weight_prod, weight_prod v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have he : (fun y => (((1 : CMatrix Z) ⊗ₖ M) *ᵥ v) (z,y)) =
      M *ᵥ fun x => v (z,x) := by
    funext y
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply, Fintype.sum_prod_type, ite_mul]
  rw [he]
  exact h _

theorem tensor_right [DecidableEq Z] (h : Bound a M) :
    Bound a (M ⊗ₖ (1 : CMatrix Z)) := by
  intro v
  rw [weight_prod_right, weight_prod_right v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have he : (fun y => ((M ⊗ₖ (1 : CMatrix Z)) *ᵥ v) (y,z)) =
      M *ᵥ fun x => v (x,z) := by
    funext y
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply, Fintype.sum_prod_type, ite_mul]
  rw [he]
  exact h _

theorem projection (P : CMatrix X) (hp : Pᴴ = P) (hs : P * P = P) : Bound 1 P := by
  intro v
  rw [one_mul]
  have hb := overlap_sq v (P *ᵥ v)
  have he : overlap v (P *ᵥ v) = (weight (P *ᵥ v) : ℂ) := by
    have hx := adjoint_pair P v (P *ᵥ v)
    rw [Matrix.mulVec_mulVec, hs, hp, overlap_self] at hx
    exact hx
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _)] at hb
  rcases (weight_nonneg (P *ᵥ v)).eq_or_lt with h | h
  · rw [← h]
    exact weight_nonneg _
  · exact (mul_le_mul_iff_left₀ h).mp (by nlinarith only [hb])

end Bound
end QuantumSwitch.Accuracy.Lower.Frame
