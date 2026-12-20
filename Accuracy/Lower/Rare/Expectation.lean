import Accuracy.Lower.Rare.Tags

/-!
# Quadratic tests assembled from two contractions

Both contractions may have many orthogonal components. The estimate
for the difference of their squared norms is uniform in the number
of components.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open QuantumSwitch.Accuracy.Lower.Frame (weight_scale)

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

structure Test (U : Type) [Fintype U] where
  value : (U → ℂ) → ℝ
  bound : ∀ v, |value v| ≤ 2 * weight v
  scale : ∀ z : ℝ, ∀ v, value ((z : ℂ) • v) = z^2 * value v
  vary : ∀ x y, weight x ≤ 1 → weight y ≤ 1 →
    |value x - value y| ≤ 4 * Real.sqrt (weight (x-y))

namespace Test

theorem weight_difference {x y : U → ℂ} (hx : weight x ≤ 1) (hy : weight y ≤ 1) :
    |weight x - weight y| ≤ 2 * Real.sqrt (weight (x-y)) := by
  have h₁ := overlap_le (le_refl (weight (x-y))) hx
  have h₂ := overlap_le hy (le_refl (weight (x-y)))
  rw [Real.sqrt_one,mul_one] at h₁
  rw [Real.sqrt_one,one_mul] at h₂
  have he : ((weight x - weight y : ℝ) : ℂ) =
      overlap (x-y) x + overlap y (x-y) := by
    rw [overlap_sub_left,overlap_sub_right,overlap_self,overlap_self,Complex.ofReal_sub]
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,he]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

theorem contracted_difference (L : (U → ℂ) →ₗ[ℂ] (V → ℂ))
    (hL : ∀ x, weight (L x) ≤ weight x) {x y : U → ℂ}
    (hx : weight x ≤ 1) (hy : weight y ≤ 1) :
    |weight (L x) - weight (L y)| ≤ 2 * Real.sqrt (weight (x-y)) := by
  refine (weight_difference ((hL x).trans hx) ((hL y).trans hy)).trans ?_
  rw [← map_sub]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hL _)) (by norm_num)

def difference (L : (U → ℂ) →ₗ[ℂ] (V → ℂ)) (M : (U → ℂ) →ₗ[ℂ] (W → ℂ))
    (hL : ∀ x, weight (L x) ≤ weight x) (hM : ∀ x, weight (M x) ≤ weight x) :
    Test U where
  value x := weight (L x) - weight (M x)
  bound x := by
    rw [abs_le]
    constructor <;> linarith only [hL x,hM x, weight_nonneg (L x), weight_nonneg (M x)]
  scale z x := by
    rw [map_smul,map_smul,weight_scale,weight_scale,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,mul_sub]
  vary x y hx hy := by
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    linarith only [contracted_difference L hL hx hy,contracted_difference M hM hx hy]

end Test
end QuantumSwitch.Accuracy.Lower.Rare
