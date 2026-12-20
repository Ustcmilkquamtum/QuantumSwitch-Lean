import QuantumSwitch.Gaussian.Moments
import QuantumSwitch.Gaussian.Rows

/-! # Exponential tails for a sum of independent squared lengths -/

open MeasureTheory Real Finset
noncomputable section
namespace QuantumSwitch.Gaussian

variable {I : Type} [Fintype I]

theorem length_mgf {t : ℝ} (ht : t < 1) :
    (∫ x, exp (t * lengthSq x) ∂standard I) = ((1-t)⁻¹)^Fintype.card I := by
  simp only [lengthSq,Finset.mul_sum,Real.exp_sum]
  rw [factor_integral (fun _ z => exp (t*‖z‖^2))]
  simp only [exp_moment ht,prod_const,card_univ]

theorem chernoff {t s : ℝ} (ht : t < 1) (hs : (1-t)⁻¹ ≤ exp (s - 1/50)) (S : Set (I → ℂ))
    (hin : ∀ x ∈ S, Fintype.card I * s ≤ t * lengthSq x) :
    (standard I).real S ≤ exp (-(Fintype.card I : ℝ)/50) := by
  have hi : Integrable (fun x => exp (t * lengthSq x)) (standard I) := by
    by_contra hn
    have h := length_mgf (I := I) ht
    rw [integral_undef hn] at h
    have : 0 < 1 - t := sub_pos.mpr ht
    exact (by positivity : 0 < ((1-t)⁻¹)^Fintype.card I).ne h
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => (exp_pos _).le)) hi (exp (Fintype.card I * s))
  apply le_of_mul_le_mul_left _ (exp_pos (Fintype.card I * s))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos _).le).trans (h.trans ?_)
  · intro x hx
    exact Real.exp_le_exp.mpr (hin x hx)
  rw [length_mgf ht,← Real.exp_add,
    show (Fintype.card I : ℝ)*s + -(Fintype.card I : ℝ)/50 =
      Fintype.card I * (s-1/50) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (sub_pos.mpr ht).le) hs _

theorem length_high (I : Type) [Fintype I] :
    (standard I).real {x | 5/4 * (Fintype.card I : ℝ) ≤ lengthSq x} ≤
      exp (-(Fintype.card I : ℝ)/50) := by
  apply chernoff (t := 1/5) (s := 1/4) (by norm_num)
  · refine le_trans ?_ (quadratic_le_exp_of_nonneg (by norm_num))
    norm_num
  intro x hx
  change _ ≤ lengthSq x at hx
  linarith

theorem length_low (I : Type) [Fintype I] :
    (standard I).real {x | lengthSq x ≤ 3/4 * (Fintype.card I : ℝ)} ≤
      exp (-(Fintype.card I : ℝ)/50) := by
  apply chernoff (t := -1/5) (s := -3/20) (by norm_num)
  · have h := exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 17/200) (by norm_num)
    rw [show (-3/20 : ℝ) - 1/50 = -(17/200 + 17/200) by norm_num,
      Real.exp_neg, Real.exp_add]
    apply (inv_le_inv₀ (by norm_num) (by positivity)).mpr
    exact le_trans (mul_self_le_mul_self (exp_pos _).le h) (by norm_num)
  intro x hx
  change lengthSq x ≤ _ at hx
  linarith

theorem length_tail (I : Type) [Fintype I] :
    (standard I).real {x | ¬(3/4 * (Fintype.card I : ℝ) ≤ lengthSq x ∧
      lengthSq x ≤ 5/4 * (Fintype.card I : ℝ))} ≤ 2 * exp (-(Fintype.card I : ℝ)/50) := by
  rw [two_mul]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _ |>.trans
    (add_le_add (length_low I) (length_high I)))
  intro x hx
  exact or_iff_not_imp_left.mpr fun hl => le_of_not_gt fun hu =>
    hx ⟨(not_le.mp hl).le,hu.le⟩

end QuantumSwitch.Gaussian
