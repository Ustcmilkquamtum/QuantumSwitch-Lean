import Accuracy.Optimal.Precision.Film

/-! # Integration on a single link and summation over shared links -/

open Matrix QIT Function MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Link
open Lower Lower.Frame Precision Precision.World Precision.Film

variable {k K : ℕ} {X I : Type} [Fintype X] [NeZero k]

theorem mass_int (l : Label K) (x : Film k K X) :
    Integrable (fun w => ∫ V, weight (x (update w l V)) ∂unitaryHaarMeasure) (law k K) := by
  have hu : Continuous (fun p : World k K × Basis k => weight (x (replace l p))) :=
    x.continuous_weight.comp (replace_continuous _)
  have hi : Integrable (fun p : World k K × Basis k => weight (x (replace l p)))
      ((law k K).prod unitaryHaarMeasure) :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact hi.integral_prod_left

theorem mass_at (l : Label K) {b : ℝ} {x y : Film k K X}
    (h : ∀ w : World k K,
      (∫ V, weight (x (update w l V)) ∂unitaryHaarMeasure) ≤
       b * ∫ V, weight (y (update w l V)) ∂unitaryHaarMeasure) :
    x.mass ≤ b * y.mass := by
  rw [mass,mass,integrate_at l x.integrable_weight,integrate_at l y.integrable_weight,
    ← integral_const_mul]
  exact integral_mono (mass_int l x) ((mass_int l y).const_mul b) h

theorem mass_add_bound [Fintype I] {x : I → Film k K X} {b : ℝ}
    (h : ∀ i, (x i).mass ≤ b) :
    (∑ i, x i).mass ≤ (Fintype.card I:ℝ)^2 * b := by
  let g := fun w => ∑ i, weight (x i w)
  have hg : Integrable g (law k K) :=
    integrable_finsetSum _ fun i _ => (x i).integrable_weight
  calc
    _ ≤ ∫ w, (Fintype.card I:ℝ)*g w ∂law k K := by
      refine integral_mono (Film.integrable_weight _) (hg.const_mul _) fun w => ?_
      simp only [ContinuousMap.sum_apply,g]
      simpa only [Finset.card_univ] using weight_sum_le Finset.univ (fun i => x i w)
    _ = (Fintype.card I:ℝ) * ∑ i, (x i).mass := by
      rw [integral_const_mul]
      unfold g
      rw [integral_finsetSum _ fun i _ => (x i).integrable_weight]
      rfl
    _ ≤ _ := by
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
          Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)) (by positivity)

end QuantumSwitch.Accuracy.Optimal.Shared.Link
