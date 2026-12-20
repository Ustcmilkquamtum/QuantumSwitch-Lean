import Accuracy.TwoSidedCorrection.ProfileAmplitude

/-!
# Product distribution and one-coordinate marginals
-/

namespace QuantumSwitch.Accuracy.TwoSided.Profile

open Finset Ports SineProfile Real

noncomputable section

variable {d L : ℕ} {c : ℝ}

def pointMass (d L : ℕ) (c : ℝ) (j : Box d L) := amplitude d L c (diagram j) ^ 2

theorem pointMass_product (j : Box d L) :
    pointMass d L c j = ∏ i, profile L c (j i).val ^ 2 := by
  rw [pointMass, diagram_amplitude, prod_pow]

theorem site_sum (f : ℕ → ℝ) :
    ∑ j : Site L, f j.val = ∑ j ∈ Icc 1 L, f j :=
  Finset.sum_attach _ _

theorem Normal.total (h : Normal L c) (d : ℕ) :
    ∑ j : Box d L, pointMass d L c j = 1 := by
  simp only [pointMass_product]
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => Site L)
    (fun _ j => profile L c j.val ^ 2)]
  simp only [site_sum (fun j => profile L c j ^ 2), h.normalized, prod_const_one]

theorem Normal.marginal (h : Normal L c) (i : Fin d) (f : ℕ → ℝ) :
    ∑ j : Box d L, pointMass d L c j * f (j i).val =
      ∑ x ∈ Icc 1 L, profile L c x ^ 2 * f x := by
  let g (k : Fin d) (x : Site L) := profile L c x.val ^ 2 * if k = i then f x.val else 1
  have he (j : Box d L) : pointMass d L c j * f (j i).val = ∏ k, g k (j k) := by
    simp only [pointMass_product, g, prod_mul_distrib]
    simp
  have hu (k : Fin d) (hk : k ∈ univ.erase i) : ∑ x, g k x = 1 := by
    simp only [g, ite_eq_right (mem_erase.mp hk).1, mul_one,
      site_sum (fun x => profile L c x ^ 2), h.normalized]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => Site L) g,
    ← mul_prod_erase _ _ (mem_univ i), prod_eq_one hu, mul_one]
  simp only [g, ite_true]
  exact site_sum (fun x => profile L c x ^ 2 * f x)

theorem Normal.variation (h : Normal L c) (hL : 0 < L) (i : Fin d) :
    ∑ j : Box d L, pointMass d L c j * |step L c (j i).val - 1| ^ 6 ≤
      8192 * (364 * π) ^ 6 * (L : ℝ)⁻¹ ^ 6 := by
  rw [h.marginal i (fun x => |step L c x - 1| ^ 6)]
  exact sixth_moment hL h.positive h.normalized

theorem Normal.end_mass (h : Normal L c) (hL : 0 < L) (i : Fin d) :
    ∑ j : Box d L, (if (j i).val = L then pointMass d L c j else 0) ≤
      8192 * π ^ 12 * (L : ℝ)⁻¹ ^ 13 := by
  have he := h.marginal i (fun x => if x = L then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_Icc, le_refl, and_true,
    ite_eq_left (show 1 ≤ L from hL)] at he
  rw [he]
  exact endpoint hL h.normalized

end

end QuantumSwitch.Accuracy.TwoSided.Profile
