import Accuracy.Optimal.Moderate.Gaussian.Tail

/-! # The high-probability region has no cutoff and all three lengths are large -/

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Prior
open Lower Lower.Frame Gaussian

variable {k : ℕ}

theorem small_exp {a : ℝ} (ha : a ≤ -12) : 3 * Real.exp a ≤ 1/4 := by
  rw [← neg_neg a,Real.exp_neg]
  have he : 12 ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  field_simp
  linarith

def typical (k : ℕ) := core k ∩ large k

theorem typical_measurable (k : ℕ) : MeasurableSet (typical k) :=
  ((core_closed k).inter (large_closed k)).measurableSet

theorem typical_mass (hk : 200 ≤ k) : 1/2 ≤ (standard (Axis k)).real (typical k) := by
  have hn : (200:ℝ) ≤ k := by exact_mod_cast hk
  have he := (core_tail k).trans (small_exp (by linarith))
  have hl := (large_tail k).trans (small_exp (by nlinarith))
  have h : (standard (Axis k)).real (typical k)ᶜ ≤ 1/2 := by
    rw [typical,Set.compl_inter]
    refine (measureReal_union_le _ _).trans ?_
    linarith
  rw [probReal_compl_eq_one_sub (typical_measurable _)] at h
  linarith

theorem plateau_lower (hk : 200 ≤ k) {f : Draw k → ℝ} (hi : Integrable f (standard (Axis k)))
    {b : ℝ} (hb : 0 ≤ b) (hn : ∀ x, 0 ≤ f x) (hf : ∀ x ∈ typical k, b ≤ f x) :
    (1/2)*b ≤ ∫ x, f x ∂standard (Axis k) := by
  refine (mul_le_mul_of_nonneg_right (typical_mass hk) hb).trans ?_
  have hs := typical_measurable k
  refine le_trans ?_ (integral_mono ((integrable_const b).indicator hs) hi ?_)
  · rw [integral_indicator_const _ hs,smul_eq_mul]
  intro x
  by_cases hx : x ∈ typical k
  · rw [Set.indicator_of_mem hx]
    exact hf x hx
  rw [Set.indicator_of_notMem hx]
  exact hn x

theorem slope_zero [NeZero k] (p : Law k) {x : Draw k} (hx : x ∈ core k) (i : Axis k) :
    wir i (fun y => (p.w y : ℂ)) x = 0 := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hi : ∀ᶠ y in nhds x, y ∈ inside k := by
    refine Filter.Eventually.mono (Filter.eventually_all.mpr
      (fun j : Fin 3 => ((array_draw j).norm.continuousAt (x:=x)).eventually
        (gt_mem_nhds (show ‖array (draw x j)‖ < 24 * Real.sqrt k by
          linarith [hx j,Real.sqrt_pos.mpr hk])))) ?_
    exact fun _ h j => (h j).le
  have he : (fun y => (p.w y:ℂ)) =ᶠ[nhds x] fun _ => (1:ℂ) :=
    hi.mono fun y hy => by simp [p.plateau y hy]
  rw [wir_congr i he,wir_const]

end QuantumSwitch.Accuracy.Optimal.Moderate.Prior
