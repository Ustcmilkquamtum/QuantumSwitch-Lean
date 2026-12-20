import Accuracy.Allocation.Test.HaarXTrace

/-! # Haar rejection identity for the data test in the allocation lemma -/

open Matrix QIT MeasureTheory Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test.HaarX
open Score Physical

variable {I H : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype H] (o : I)

omit [Nonempty I] [DecidableEq I] in
theorem bell_mass (A : CMatrix I) :
    mass (bellScale I • A) = mass A / Fintype.card I := by
  rw [mass_abs,mass_abs,div_eq_inv_mul,Finset.mul_sum]
  simp only [Matrix.smul_apply,norm_smul,mul_pow,bell_norm]

theorem residual_one (V : CMatrix I) :
    mass (bellScale I • (V - (V.trace / (Fintype.card I:ℂ)) • (1 : CMatrix I))) =
      (mass V - ‖V.trace‖^2 / Fintype.card I) / Fintype.card I := by
  let c := V.trace / (Fintype.card I:ℂ)
  have hz : (V - c • (1 : CMatrix I)).trace = 0 := by
    rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
    unfold c
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),sub_self]
  have ht : (c * star V.trace).re = ‖V.trace‖^2 / Fintype.card I := by
    rw [show c = V.trace / (Fintype.card I:ℂ) from rfl,div_mul_eq_mul_div,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_natCast,
      ← Complex.ofReal_div,Complex.ofReal_re]
  rw [bell_mass]
  change mass (V - c • (1 : CMatrix I)) / _ = _
  rw [mass,Matrix.conjTranspose_sub,Matrix.mul_sub,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,
    hz,smul_zero,sub_zero,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,
    Matrix.trace_smul,Matrix.trace_conjTranspose,smul_eq_mul,Complex.sub_re,ht]
  rfl

omit [Nonempty I] in
/-- The residual is the Bell input amplitude after subtracting the
projection onto the normalized Bell ket, component by component. -/
theorem residual_entries (V : H → CMatrix I) :
    residual V = ∑ h, ∑ a, ∑ i,
      ‖bellScale I * V h a i -
        (if a = i then bellScale I * (bellScale I * ∑ j, bellScale I * V h j j) else 0)‖^2 := by
  unfold residual
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mass_abs,Fintype.sum_prod_type,← Finset.mul_sum,← mul_assoc (bellScale I),
    bell_square]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases he : a = i <;>
    simp [Matrix.smul_apply,he,div_eq_inv_mul,Matrix.trace,mul_sub,mul_left_comm (bellScale I)]

theorem rejected_integrable (V : H → CMatrix I) :
    Integrable (fun U => rejected V (x o U)) unitaryHaarMeasure :=
  integrable_finsetSum _ fun h _ => reject_integrable o (V h)

/-- The two terms given by the first and second Haar moments. -/
theorem intermediate (V : H → CMatrix I) :
    (∫ U, rejected V (x o U) ∂unitaryHaarMeasure) =
      (∑ h, mass (V h)) / Fintype.card I -
        ((∑ h, mass (V h)) + ∑ h, ‖(V h).trace‖^2) /
          ((Fintype.card I:ℝ) * (Fintype.card I + 1)) := by
  unfold rejected
  rw [integral_finsetSum _ (fun h _ => reject_integrable o (V h))]
  simp only [rejected_mean_one,Finset.sum_sub_distrib,← Finset.sum_div,
    Finset.sum_add_distrib]

/-- Equation (alloc-x) for arbitrary finite memory H. -/
theorem second (V : H → CMatrix I) :
    (∫ U, rejected V (x o U) ∂unitaryHaarMeasure) =
      ((Fintype.card I:ℝ) / (Fintype.card I + 1)) * residual V := by
  rw [intermediate]
  simp only [residual,residual_one,← Finset.sum_div,Finset.sum_sub_distrib]
  field_simp
  ring

include o in
theorem residual_bound (V : H → CMatrix I) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ y : Ket I, mass y = 1 → rejected V y ≤ b) : residual V ≤ 2*b := by
  have he := integral_mono (rejected_integrable o V) (integrable_const b)
    (fun U => h (x o U) (x_mass o U))
  rw [second,integral_const,probReal_univ,one_smul,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at he
  have hn : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card I:ℝ))
  nlinarith

end QuantumSwitch.Accuracy.Allocation.Test.HaarX
