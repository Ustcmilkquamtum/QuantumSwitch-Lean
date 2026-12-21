import Accuracy.Optimal.Moments.Blocks

/-!
# The boundary gain after pulling a replacement back through the slot

The metric contributes before the sum over the fresh visible coordinate.
Contracting the two k-dimensional indices has squared norm k.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments.Slot
open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate

variable {k : ℕ} {X Y : Register} (S : Slot k X Y)

theorem pullRow_apply (c e : Bit) (u : Fin k × Fin k × X → ℂ) :
    S.pullRow c e *ᵥ u =
      ∑ i : Fin k, fun x => (((S.batch c)ᴴ * S.batch e) *ᵥ fun t => u (i,t)) (i,x) := by
  funext x
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec,dotProduct]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← S.pull_hit_entry c e i t.1 x t.2]
  rfl

theorem component_le (v : Fin k × X → ℂ) (i : Fin k) :
    weight (fun x => v (i,x)) ≤ weight v := by
  rw [weight_prod v]
  exact Finset.single_le_sum (f := fun j => weight (fun x => v (j,x)))
    (fun _ _ => weight_nonneg _) (Finset.mem_univ i)

variable {S} {C z : ℝ}

theorem Local.pull (h : S.Local C z) {c e : Bit} (hne : c ≠ e) :
    Bound ((C*z)^2/k) (S.pullRow c e) := by
  intro u
  rw [S.pullRow_apply]
  apply le_trans (weight_sum_le _ _)
  have hb := h.cross hne
  rw [Finset.card_univ,Fintype.card_fin,weight_prod u]
  calc
    _ ≤ (k:ℝ) * ∑ i : Fin k, ((C*z/k)^2 *
          weight (fun t : Fin k × X => u (i,t))) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
          exact Finset.sum_le_sum fun i _ => (component_le _ i).trans (hb _)
    _ = _ := by
      rw [← Finset.mul_sum,← mul_assoc]
      by_cases hk : (k:ℝ) = 0
      · simp [hk]
      field_simp

/-- The two one-sided estimates also apply when the row is on the left. -/
theorem Local.row_adjoint (h : S.Local C z) (hc : 0 ≤ C) (c e : Bit) :
    Bound (C/k) (S.hitRow c e)ᴴ := (h.row c e).adjoint (by positivity)

theorem Local.pull_adjoint (h : S.Local C z) {c e : Bit} (hne : c ≠ e) :
    Bound ((C*z)^2/k) (S.pullRow c e)ᴴ := (h.pull hne).adjoint (by positivity)

end QuantumSwitch.Accuracy.Optimal.Moments.Slot
