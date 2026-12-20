import Accuracy.Lower.Frame.RawBlock

/-!
# Three squared norms before the output inverse filter

These identities isolate the ordinary matrix action of an endpoint,
the Bell test on the middle X coordinate, and the actions indexed by
a pair of earlier blocks.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

variable {k : ℕ} {R S : Type} [Fintype R] [Fintype S]
  {a : ℝ} {B : Matrix (S × Fin k) (R × Fin k) ℂ}

theorem close_score (B : Matrix (S × Fin k) (R × Fin k) ℂ)
    (v : Block k R × Pair k → ℂ) :
    weight (closeRaw B *ᵥ v) =
      ((k : ℝ)⁻¹)^2 * ∑ x, weight (B *ᵥ tied v x) := by
  let f : Fin k × (S × Fin k) ≃ S × Pair k :=
    { toFun := fun p => (p.2.1,p.1,p.2.2)
      invFun := fun p => (p.2.1,p.1,p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← weight_reindex f, weight_prod, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have he : (fun y => (closeRaw B *ᵥ v) (f (x,y))) = (k : ℂ)⁻¹ • (B *ᵥ tied v x) := by
    funext y
    exact close_apply B v y.1 x y.2
  rw [he, weight_scale, norm_inv, Complex.norm_natCast]

theorem bell_score [DecidableEq R] (v : Block k R × Pair k → ℂ) :
    weight (core true (bellTest k R) *ᵥ v) = (k : ℝ)⁻¹ * ∑ x, weight (tied v x) := by
  rw [← weight_reindex (Equiv.prodAssoc (Fin k) R (Fin k)).symm, weight_prod, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have he : (fun y => (core true (bellTest k R) *ᵥ v) ((x,y.1),y.2)) = bell k • tied v x := by
    funext y
    exact bell_test_apply v x y.1 y.2
  exact (congrArg weight he).trans (by rw [weight_scale, bell_norm_sq])

def slab (v : Block k R × Pair k → ℂ) (p : Pair k) (j : Fin k) (u : R × Fin k) :=
  v ((p,u.1),j,u.2)

theorem byBlock_score (B : Matrix (S × Fin k) (R × Fin k) ℂ)
    (v : Block k R × Pair k → ℂ) :
    weight (core false (byBlock B) *ᵥ v) =
      ∑ p, ∑ j, weight (B *ᵥ slab v p j) := by
  let f : (Pair k × Fin k × S × Fin k) ≃ ((Block k S × Fin k) × Fin k) :=
    { toFun := fun p => (((p.1,p.2.2.1),p.2.2.2),p.2.1)
      invFun := fun z => (z.1.1.1,z.2,z.1.1.2,z.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← weight_reindex f, weight_prod]
  apply Finset.sum_congr rfl
  intro p _
  rw [weight_prod]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg weight
  funext y
  exact byBlock_apply B v p y.1 y.2 j

theorem close_general [DecidableEq R] (h : Bound a B) (v : Block k R × Pair k → ℂ) :
    weight (closeRaw B *ᵥ v) ≤
      ((k : ℝ)⁻¹ * a) * weight (core true (bellTest k R) *ᵥ v) := by
  rw [close_score, bell_score]
  have ht : ∑ x, weight (B *ᵥ tied v x) ≤ a * ∑ x, weight (tied v x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => h _
  calc
    _ ≤ ((k : ℝ)⁻¹)^2 * (a * ∑ x, weight (tied v x)) :=
      mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = _ := by ring

end QuantumSwitch.Accuracy.Lower.Frame
