import Accuracy.Blocks.Circle

/-! # Comparing upper and lower estimates at two radii -/

open Matrix QIT MeasureTheory
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks

variable {A : Type} [Fintype A] {q : ℕ} {f : A → ℂ → ℂ}
  {F : ℂ → ℝ} {l u w ε : ℝ}

theorem compare_means (hf : ∀ i, Degree q (f i))
    (hF : ∀ z, F z = 2 * ∑ i, ‖f i z‖^2)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hl : ∀ z : Circle, l ≤ F (r * (z : ℂ))) (hu : ∀ z : Circle, F (z : ℂ) ≤ u) :
    l ≤ u := by
  have hi (t : ℝ) : Integrable (fun z : Circle => F (t * (z : ℂ))) circleLaw := by
    simp only [hF]
    exact (integrable_finsetSum _ (fun i _ => (hf i).integrable t)).const_mul (2 : ℝ)
  have hb : Integrable (fun z : Circle => F (z : ℂ)) circleLaw := by simpa using hi 1
  have h₁ := integral_mono (integrable_const _ : Integrable (fun _ : Circle => l) circleLaw)
    (hi r) hl
  have h₂ := integral_mono hb (integrable_const _ : Integrable (fun _ : Circle => u) circleLaw) hu
  simp only [integral_const,probReal_univ,one_smul] at h₁ h₂
  refine h₁.trans (le_trans ?_ h₂)
  simp only [hF,integral_const_mul]
  have hc (i : A) : Integrable (fun z : Circle => ‖f i (z : ℂ)‖^2) circleLaw := by
    simpa using (hf i).integrable 1
  rw [integral_finsetSum _ (fun i _ => (hf i).integrable r),
    integral_finsetSum _ (fun i _ => hc i)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hf i).radial hr hr')
    (by norm_num)

theorem compare_radii (hf : ∀ i, Degree q (f i))
    (hF : ∀ z, F z = 2 * ∑ i, ‖f i z‖^2)
    (hw : 1/3 ≤ w) (hq : 0 < q)
    (h : ∀ z, ‖z‖ ≤ 1 → loss z * (w - q * loss z) - 50 * Real.sqrt ε ≤ F z ∧
      F z ≤ loss z * w + 50 * Real.sqrt ε) :
    1/3600 ≤ q * Real.sqrt ε := by
  let b : ℝ := 1 / (6 * (q : ℝ))
  let r := Real.sqrt (1-b)
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := (div_le_iff₀ (by positivity : 0 < 6 * (q : ℝ))).mpr (by linarith)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r ≤ 1 := by rw [show r = Real.sqrt _ from rfl,Real.sqrt_le_iff]; constructor <;> linarith
  have hl (z : Circle) : b * (w - q * b) - 50 * Real.sqrt ε ≤ F (r * (z : ℂ)) := by
    have hz : ‖(r : ℂ) * z‖ = r := by
      rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg hr]
    have he : loss ((r : ℂ) * z) = b := by
      rw [loss,hz,show r = Real.sqrt (1-b) from rfl,Real.sq_sqrt (by linarith),sub_sub_cancel]
    have ht := (h _ (hz.le.trans hr')).1
    rwa [he] at ht
  have hu (z : Circle) : F (z : ℂ) ≤ 50 * Real.sqrt ε := by
    simpa [loss] using (h z (Circle.norm_coe z).le).2
  have hv := compare_means hf hF hr hr' hl hu
  have hx : (q : ℝ) * b = 1/6 := by unfold b; field_simp
  have hy := mul_le_mul_of_nonneg_left (show (1 : ℝ)/6 ≤ w - q*b by linarith) hb.le
  have hz := mul_le_mul_of_nonneg_left
    (show b * (1/6) ≤ 100 * Real.sqrt ε by linarith) (Nat.cast_nonneg (α := ℝ) q)
  linarith

end QuantumSwitch.Accuracy.Blocks
