import Accuracy.Optimal.Moderate.Gaussian.Plateau
import Accuracy.Optimal.Moderate.Gaussian.Order

/-! # A lower bound for the ideal visible signal after truncation -/

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Prior
open Lower Lower.Frame Gaussian

variable {k : ℕ}

theorem coord_weight (x : Draw k) (j : Fin 3) :
    weight (coord x j) = (k:ℝ)⁻¹ * lengthSq (draw x j) := by
  change weight ((scale k:ℂ) • draw x j) = _
  rw [weight_scale,Complex.norm_real,Real.norm_eq_abs,sq_abs,scale_sq]
  rfl

theorem coord_weight_continuous (j : Fin 3) :
    Continuous (fun x : Draw k => weight (coord x j)) :=
  continuous_finsetSum _ fun _ _ => (coord_continuous _ _).norm.pow _

theorem product_lower [NeZero k] {x : Draw k} (hx : x ∈ large k) :
    ((3/4:ℝ)*k)^3 ≤ ∏ j, weight (coord x j) := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he (j : Fin 3) : (3/4:ℝ)*k ≤ weight (coord x j) := by
    rw [coord_weight,le_inv_mul_iff₀ hk]
    exact le_trans (le_of_eq (by ring)) (hx j)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun _ => (3/4:ℝ)*k)
      (by intros; positivity) fun j _ => he j

theorem Law.ideal [NeZero k] (p : Law k) (hk : 200 ≤ k) :
    (k:ℝ)^3 / 8 ≤ (p.mean fun x => ((∏ j, weight (coord x j) : ℝ) : ℂ)).re := by
  let F := fun x : Draw k => ((∏ j, weight (coord x j) : ℝ) : ℂ)
  have hf : Continuous F := Complex.continuous_ofReal.comp
    (continuous_finsetProd _ fun _ _ => coord_weight_continuous _)
  rw [p.mean_re hf,le_inv_mul_iff₀ p.normal_pos]
  refine le_trans ?_ (plateau_lower hk (p.weighted_re hf) (b:=((3/4:ℝ)*k)^3)
    (by positivity) ?_ ?_)
  · refine (mul_le_mul_of_nonneg_right p.normal_le (by positivity)).trans ?_
    rw [one_mul,mul_pow,← mul_assoc,div_eq_inv_mul]
    gcongr
    norm_num
  · intro x
    rw [show (F x).re = _ from Complex.ofReal_re _]
    exact mul_nonneg (p.bounds x).1 (Finset.prod_nonneg fun _ _ => weight_nonneg _)
  intro x hx
  rw [p.plateau x (core_inside hx.1),one_mul,show (F x).re = _ from Complex.ofReal_re _]
  exact product_lower hx.2

end QuantumSwitch.Accuracy.Optimal.Moderate.Prior
