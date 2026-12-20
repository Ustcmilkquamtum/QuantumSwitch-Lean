import Accuracy.Score.Polar.Cone

/-! # A congruence kernel with constant mass on the positive cone -/

open Matrix QIT MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I]
  {f g : Herm I → ℝ≥0∞}

open Classical in
def kernel (f : Herm I → ℝ≥0∞) (C : Herm I) (K : CMatrix I) : ℝ≥0∞ :=
  if IsUnit K then (J K)⁻¹ * f (congruence K⁻¹ C) else 0

theorem measurable_transport :
    Measurable (fun x : Herm I × CMatrix I => congruence x.2⁻¹ x.1) := by
  let R (x : Herm I × CMatrix I) := (x.2⁻¹,x.1)
  let C (x : CMatrix I × Herm I) := congruence x.1 x.2
  have hr : Measurable R := by
    unfold R
    exact Measurable.prodMk ((measurable_inv I).comp measurable_snd) measurable_fst
  have hc : Measurable C := (continuous_congruence I).measurable
  have hp := hc.comp hr
  simp only [Function.comp_def, R, C] at hp
  exact hp

theorem kernel_measurable (hf : Measurable f) :
    Measurable (kernel f).uncurry := by
  classical
  unfold Function.uncurry kernel
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (open_units I).measurableSet.preimage measurable_snd
  · have h := (((measurable_J I).comp (measurable_snd (α := ↥(Herm I)))).inv).mul
      (hf.comp measurable_transport)
    simp only [Function.comp_def, Pi.mul_def, Pi.inv_def] at h
    exact h

theorem kernel_fixed (hf : Measurable f) (C : Herm I) : Measurable (kernel f C) :=
  (kernel_measurable hf).comp (measurable_const.prodMk measurable_id)

theorem kernel_mul {A : CMatrix I} (hA : IsUnit A) (X : CMatrix I) :
    kernel f (gram A) (X * A) = (J A)⁻¹ * kernel f 1 X := by
  classical
  have h : IsUnit (X * A) → IsUnit X := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_of_mul_isUnit_left
  unfold kernel
  by_cases hx : IsUnit X
  · have hg : gram (1 : CMatrix I) = 1 := Subtype.ext (by simp [gram])
    rw [ite_eq_left (hx.mul hA), ite_eq_left hx, Matrix.mul_inv_rev, congruence_mul, congruence_gram,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), hg,
      J_mul, ENNReal.mul_inv (Or.inr (J_ne_top _)) (Or.inl (J_ne_top _))]
    ac_rfl
  rw [ite_eq_right (mt h hx), ite_eq_right hx, mul_zero]

theorem kernel_constant (ν : Measure (CMatrix I)) [IsAddHaarMeasure ν] (hf : Measurable f)
    {C : Herm I} (hc : C ∈ cone I) :
    (∫⁻ K, kernel f C K ∂ν) = ∫⁻ K, kernel f 1 K ∂ν := by
  obtain ⟨A,hA,rfl⟩ := mem_cone_iff.mp hc
  have h := right_scale ν hA (kernel_fixed hf (gram A))
  simp_rw [kernel_mul hA, lintegral_const_mul _ (kernel_fixed hf 1)] at h
  have hh := congrArg (J A * ·) h
  rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (J_ne_zero hA) (J_ne_top A),
      one_mul, one_mul] at hh
  exact hh.symm

theorem kernel_congruence (η : Measure (Herm I)) [IsAddHaarMeasure η]
    (hf : Measurable f) (hg : Measurable g) (hs : ∀ C, g C ≠ 0 → C ∈ cone I)
    (K : CMatrix I) :
    (∫⁻ C, f C * g (congruence K C) ∂η) = ∫⁻ C, kernel f C K * g C ∂η := by
  classical
  by_cases hk : IsUnit K
  · have ht : Measurable (fun C => f (congruence K⁻¹ C)) :=
      hf.comp (congruence K⁻¹).continuous_of_finiteDimensional.measurable
    have h := congruence_scale η hk (f := fun C => f (congruence K⁻¹ C) * g C) (ht.mul hg)
    simp only [← congruence_mul, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hk), congruence_one] at h
    simp only [kernel, ite_eq_left hk, mul_assoc]
    rw [lintegral_const_mul _ (f := fun C => f (congruence K⁻¹ C) * g C) (ht.mul hg)]
    exact h
  have hz (C : Herm I) : g (congruence K C) = 0 := by
    by_contra h
    exact hk (congruence_unit (hs _ h))
  simp only [kernel, ite_eq_right hk, hz, mul_zero, zero_mul]

end QuantumSwitch.Accuracy.Score.Polar
