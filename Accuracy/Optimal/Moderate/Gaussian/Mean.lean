import Accuracy.Optimal.Moderate.Gaussian.Basic

/-! # Linear operations under the normalized, compactly supported prior -/

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Prior.Law
open Lower Lower.Frame Gaussian

variable {k : ℕ} (p : Law k) {F G : Draw k → ℂ}

theorem normal_pos : 0 < p.normal := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) p.mass

theorem normal_le : p.normal ≤ 1 := by
  have hi := p.regular.continuous.integrable_of_hasCompactSupport (μ:=standard (Axis k)) p.compact
  simpa only [normal,integral_const,probReal_univ,one_smul] using
    integral_mono hi (integrable_const (1:ℝ)) (fun x => (p.bounds x).2)

theorem normal_inv : p.normal⁻¹ ≤ 2 := by
  rw [inv_le_iff_one_le_mul₀ p.normal_pos]
  linarith [show 1/2 ≤ p.normal from p.mass]

theorem w_continuous : Continuous (fun x => (p.w x:ℂ)) :=
  Complex.continuous_ofReal.comp p.regular.continuous

theorem w_compact : HasCompactSupport (fun x => (p.w x:ℂ)) :=
  p.compact.comp_left Complex.ofReal_zero

theorem weighted (hf : Continuous F) :
    Integrable (fun x => (p.w x:ℂ) * F x) (standard (Axis k)) :=
  (p.w_continuous.mul hf).integrable_of_hasCompactSupport p.w_compact.mul_right

theorem mean_const (z : ℂ) : p.mean (fun _ => z) = z := by
  rw [mean,integral_mul_const,integral_complex_ofReal,← mul_assoc]
  have he : (p.normal:ℂ) ≠ 0 := by exact_mod_cast p.normal_pos.ne'
  rw [show (∫ x, p.w x ∂standard (Axis k)) = p.normal from rfl,inv_mul_cancel₀ he,one_mul]

theorem mean_add (hf : Continuous F) (hg : Continuous G) :
    p.mean (fun x => F x + G x) = p.mean F + p.mean G := by
  simp only [mean,mul_add,integral_add (p.weighted hf) (p.weighted hg)]

theorem mean_sub (hf : Continuous F) (hg : Continuous G) :
    p.mean (fun x => F x - G x) = p.mean F - p.mean G := by
  simp only [mean,mul_sub,integral_sub (p.weighted hf) (p.weighted hg)]

theorem mean_mul_const (F : Draw k → ℂ) (z : ℂ) :
    p.mean (fun x => F x * z) = p.mean F * z := by
  simp only [mean,← mul_assoc,integral_mul_const]

theorem mean_const_mul (z : ℂ) (F : Draw k → ℂ) :
    p.mean (fun x => z * F x) = z * p.mean F := by
  simp_rw [mul_comm z]
  exact p.mean_mul_const F z

theorem mean_smul (z : ℂ) (F : Draw k → ℂ) :
    p.mean (z • F) = z • p.mean F := p.mean_const_mul _ _

theorem mean_neg (F : Draw k → ℂ) : p.mean (fun x => -F x) = -p.mean F := by
  simp only [mean,mul_neg,integral_neg]

theorem mean_conj (F : Draw k → ℂ) :
    p.mean (fun x => conj (F x)) = conj (p.mean F) := by
  simp only [mean,map_mul,map_inv₀,Complex.conj_ofReal,← integral_conj]

theorem mean_sum {I : Type} (s : Finset I) {f : I → Draw k → ℂ}
    (h : ∀ i ∈ s, Continuous (f i)) :
    p.mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, p.mean (f i) := by
  simp only [mean,Finset.mul_sum]
  rw [integral_finsetSum _ fun i hi => p.weighted (h i hi),Finset.mul_sum]

theorem mean_congr (h : ∀ x, Good x → F x = G x) : p.mean F = p.mean G := by
  unfold mean
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ tsupport p.w
  · exact congrArg ((p.w x:ℂ) * ·) (h x (p.support x hx))
  simp [image_eq_zero_of_notMem_tsupport hx]

end QuantumSwitch.Accuracy.Optimal.Moderate.Prior.Law
