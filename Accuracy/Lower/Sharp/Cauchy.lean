import Accuracy.Lower.Ordered

/-!
# First derivatives of finite private vectors

The domain is one complex variable. Coordinate derivatives give a
vector, and testing against that very vector gives Cauchy's estimate
for its squared Euclidean norm, independently of the history count.
-/

open Matrix QIT
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.FirstOrder

variable {J K : Type} [Fintype J]

def Entire (f : ℂ → J → ℂ) : Prop := ∀ j, Differentiable ℂ (fun z => f z j)

def tangent (f : ℂ → J → ℂ) : J → ℂ := fun j => deriv (fun z => f z j) 0

variable {f g : ℂ → J → ℂ}

omit [Fintype J] in
theorem Entire.derivative (hf : Entire f) (j : J) :
    HasDerivAt (fun z => f z j) (tangent f j) 0 := (hf j 0).hasDerivAt

theorem Entire.test (hf : Entire f) (u : J → ℂ) :
    Differentiable ℂ (fun z => overlap u (f z)) := by
  exact Differentiable.fun_sum (fun j _ => (hf j).const_mul _)

theorem Entire.test_derivative (hf : Entire f) (u : J → ℂ) :
    HasDerivAt (fun z => overlap u (f z)) (overlap u (tangent f)) 0 := by
  exact HasDerivAt.fun_sum (fun j _ => (hf.derivative j).const_mul _)

theorem Entire.apply (hf : Entire f) (A : Matrix K J ℂ) :
    Entire (fun z => A *ᵥ f z) :=
  fun k => Differentiable.fun_sum (fun j _ => (hf j).const_mul (A k j))

theorem Entire.tangent_apply (hf : Entire f) (A : Matrix K J ℂ) :
    tangent (fun z => A *ᵥ f z) = A *ᵥ tangent f := by
  funext k
  apply HasDerivAt.deriv
  exact HasDerivAt.fun_sum (fun j _ => (hf.derivative j).const_mul (A k j))

omit [Fintype J] in
theorem Entire.residual (hf : Entire f) (hg : Entire g) :
    Entire (fun z => f z - z • g z) :=
  fun j => (hf j).sub (differentiable_id.mul (hg j))

omit [Fintype J] in
theorem Entire.tangent_residual (hf : Entire f) (hg : Entire g) :
    tangent (fun z => f z - z • g z) = tangent f - g 0 := by
  funext j
  have he := (hf.derivative j).sub ((hasDerivAt_id' (0:ℂ)).mul (hg.derivative j))
  simp only [one_mul, zero_mul, add_zero] at he
  exact he.deriv

theorem Entire.cauchy (hf : Entire f) {m : ℕ} (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z : ℂ, ‖z‖ = (Real.sqrt m)⁻¹ → weight (f z) ≤ B) :
    weight (tangent f) ≤ (m:ℝ) * B := by
  have hr : 0 < (Real.sqrt m)⁻¹ := by positivity
  have ht := weight_nonneg (tangent f)
  have he : ‖deriv (fun z => overlap (tangent f) (f z)) 0‖ ≤
      (Real.sqrt (weight (tangent f)) * Real.sqrt B) / (Real.sqrt m)⁻¹ := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hf.test (tangent f)).diffContOnCl
    intro z hz
    exact overlap_le le_rfl (hb z (by simpa [Metric.mem_sphere] using hz))
  rw [(hf.test_derivative _).deriv, overlap_self, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht, div_inv_eq_mul] at he
  rcases ht.eq_or_lt with hzero|hpos
  · exact hzero.ge.trans (by positivity)
  have hs := pow_le_pow_left₀ ht he 2
  rw [mul_pow, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hB, Real.sq_sqrt (by positivity)] at hs
  apply le_of_mul_le_mul_left _ hpos
  linarith

end QuantumSwitch.Accuracy.Lower.FirstOrder
