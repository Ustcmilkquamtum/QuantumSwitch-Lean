import Accuracy.Optimal.Shared.TapeBound

/-! # A common tape cutoff for all directed column moments -/

open Matrix QIT
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal
open Shared Lower Lower.Frame

namespace Shared.TapeLayout

theorem half_tilt {θ : ℝ} (ht : 0 < θ) (hl : θ ≤ 1/2) :
    Real.exp θ - 1 ≤ 2 * θ := by
  have he := Real.add_one_le_exp (-θ)
  rw [Real.exp_neg,inv_eq_one_div,le_div_iff₀ (Real.exp_pos _)] at he
  apply le_of_mul_le_mul_left _ (show 0 < 1-θ by linarith)
  nlinarith

theorem cutoff_size {θ H L : ℝ} (ht : 0 < θ) (he : H = 32/θ^2)
    (hl : 1 ≤ L) (k : ℕ) [NeZero k] :
    ∃ h : ℕ, 0 < h ∧ (k:ℝ) + ((h-1:ℕ):ℝ) + k ≤ (H+3)*k*L ∧
      32 * (k:ℝ) * L ≤ θ^2 * h := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hkL := one_le_mul_of_one_le_of_one_le hk hl
  have hh : 0 < H := he.symm ▸ by positivity
  let h := ⌈H*k*L⌉₊
  have h₁ : H*k*L ≤ h := Nat.le_ceil _
  have h₂ : (h:ℝ) < H*k*L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hp : 0 < h := Nat.ceil_pos.mpr (by positivity)
  refine ⟨h,hp,?_,?_⟩
  · have hm : ((h-1:ℕ):ℝ) ≤ h := by exact_mod_cast Nat.sub_le _ _
    nlinarith [le_mul_of_one_le_right (show 0 ≤ (k : ℝ) by positivity) hl]
  · rw [he,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h₁
    rwa [mul_comm (θ^2)]

theorem cutoff_error {k h : ℕ} {A L θ : ℝ} (ha : 1 ≤ A) (hl : 1 ≤ L)
    (ht : 0 < θ) (ht' : θ ≤ 1/2) (he : Real.exp θ - 1 ≤ 1/A)
    (hs : 32 * (k:ℝ) * L ≤ θ^2 * h) :
    symDimension k h * Real.exp (-θ*h) * Real.exp (A*k*L*(Real.exp θ-1)) ≤
      Real.exp (-(k*L)) := by
  have hθ : θ^2 ≤ θ := by nlinarith
  have hx : θ^2 * (h:ℝ) ≤ θ*h := mul_le_mul_of_nonneg_right hθ (by positivity)
  have hy : θ * (h:ℝ) ≤ h := mul_le_of_le_one_left (by positivity) (by linarith)
  have hk := le_mul_of_one_le_right (show 0 ≤ (k : ℝ) by positivity) hl
  have hkh : k ≤ h := by
    have : (k:ℝ) ≤ h := by linarith
    exact_mod_cast this
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (symDimension_decay hkh ht (by linarith)) (Real.exp_pos _).le) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have he' := (le_div_iff₀ (show 0 < A by linarith)).mp he
  have hw := mul_le_mul_of_nonneg_right he' (show (0:ℝ) ≤ k*L by positivity)
  linarith only [hs,hx,hw,hk,Nat.cast_nonneg (α:=ℝ) k]

end Shared.TapeLayout
namespace Moments
open Shared.TapeLayout

theorem tape_cut : TapeCut := by
  intro A ha
  let θ := 1 / (2*A)
  have ha' : 0 < A := by linarith
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ ≤ 1/2 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he : Real.exp θ - 1 ≤ 1/A :=
    (half_tilt ht ht').trans_eq (by unfold θ; field_simp)
  let H := 32 / θ^2
  have hh : 0 < H := by unfold H; positivity
  refine ⟨H+3,by positivity,1,?_⟩
  intro k q inst _ hl P hp
  obtain ⟨h,hh',hs,hθ⟩ := cutoff_size ht (rfl : H = _) hl k
  obtain ⟨F⟩ := rowRule_exists (Fin k) q
  refine ⟨trim k q (h-1),trim_adjoint _ _ _,trim_square _ _ _,trim_interp hs,fun V =>
    (trim_tail F hh' ht he P hp V).trans (cutoff_error ha hl ht ht' he hθ)⟩

end Moments
end QuantumSwitch.Accuracy.Optimal
