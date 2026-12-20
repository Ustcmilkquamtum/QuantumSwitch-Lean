import Accuracy.Score.Polar.Volume
import Accuracy.Score.Wirtinger.Descent
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # Haar disintegration over the positive Gram cone -/

open Matrix QIT MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (ν : Measure (CMatrix I)) [IsAddHaarMeasure ν] (η : Measure (Herm I)) [IsAddHaarMeasure η]
  {f : CMatrix I → ℝ≥0∞}

abbrev Rotation (I : Type) [Fintype I] [DecidableEq I] := Matrix.unitaryGroup I ℂ

theorem rotate_right :
    IsMulRightInvariant (unitaryHaarMeasure (a := I)) := by
  have h : IsHaarMeasure (unitaryHaarMeasure (a := I)) := by
    unfold unitaryHaarMeasure
    infer_instance
  exact ⟨fun _ => isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

omit [Nonempty I] in
theorem rotation_gram (U : Rotation I) (K : CMatrix I) :
    gram (U.val * K) = gram K := by
  have hu : U.valᴴ * U.val = 1 := U.property.1
  apply Subtype.ext
  change (U.val * K)ᴴ * (U.val * K) = Kᴴ * K
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ, hu, one_mul]

omit [Nonempty I] in
theorem rotation_invariant (hf : Measurable f) (U : Rotation I) :
    (∫⁻ K, f (U.val * K) ∂ν) = ∫⁻ K, f K ∂ν := by
  have hg : gram U.val = 1 := by
    exact Subtype.ext U.property.1
  have hu : IsUnit U.val := Wirtinger.gram_unit (show IsUnit (gram U.val).val by
    rw [hg]; exact isUnit_one)
  rw [left_scale ν hu hf, ← D_gram, hg]
  simp [D]

def orbitMean (f : CMatrix I → ℝ≥0∞) (K : CMatrix I) :=
  ∫⁻ U : Rotation I, f (U.val * K) ∂unitaryHaarMeasure

theorem orbit_measurable (hf : Measurable f) : Measurable (orbitMean f) :=
  (hf.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst).measurable).lintegral_prod_right'

theorem flat_average (hf : Measurable f) :
    (∫⁻ K, orbitMean f K ∂ν) = ∫⁻ K, f K ∂ν := by
  unfold orbitMean
  have hm : Measurable (fun x : CMatrix I × Rotation I => f (x.2.val * x.1)) :=
    hf.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst).measurable
  rw [lintegral_lintegral_swap (f := fun (K : CMatrix I) (U : Rotation I) => f (U.val * K))
    hm.aemeasurable]
  simp_rw [rotation_invariant ν hf]
  simp

theorem orbit_congr {A B : CMatrix I} (hu : IsUnit A) (h : gram B = gram A) :
    orbitMean f B = orbitMean f A := by
  let _ := rotate_right (I := I)
  obtain ⟨V, rfl⟩ := Wirtinger.same_orbit hu (show Wirtinger.gram B = Wirtinger.gram A
    from congrArg Subtype.val h)
  have hv : V.valᵀ ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul,
      show V.valᴴ * V.val = 1 from V.property.1, Matrix.transpose_one]
  let W : Rotation I := ⟨V.valᵀ,hv⟩
  have he (U : Rotation I) : U.val * Wirtinger.act V A = (U * W).val * A :=
    (Matrix.mul_assoc U.val W.val A).symm
  simp only [orbitMean, he]
  exact lintegral_mul_right_eq_self (μ := unitaryHaarMeasure)
    (fun U : Rotation I => f (U.val * A)) W

open Classical in
def base (C : Herm I) : CMatrix I :=
  if C ∈ cone I then CFC.sqrt C.val else 0

theorem base_measurable (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Measurable (base (I := I)) := by
  classical
  have h : ContinuousOn (fun C : Herm I => CFC.sqrt C.val) (cone I) := by
    apply CFC.continuousOn_sqrt.comp continuous_subtype_val.continuousOn
    exact fun C hC => (show C.val.PosDef from hC).posSemidef.nonneg
  exact h.measurable_piecewise continuousOn_const (cone_open I).measurableSet

omit [Nonempty I] in
theorem base_gram {C : Herm I} (h : C ∈ cone I) : gram (base C) = C := by
  classical
  apply Subtype.ext
  change (base C)ᴴ * base C = C.val
  rw [base, ite_eq_left h, sqrt_adjoint, CFC.sqrt_mul_sqrt_self _
    (show C.val.PosDef from h).posSemidef.nonneg]

theorem flat_polar (hf : Measurable f) :
    (∫⁻ K in {K : CMatrix I | IsUnit K}, f K ∂ν) =
      ratio ν η * ∫⁻ C in cone I, ∫⁻ U : Rotation I,
        f (U.val * CFC.sqrt C.val) ∂unitaryHaarMeasure ∂η := by
  let sf := {K : CMatrix I | IsUnit K}
  let g := sf.indicator f
  have hm : Measurable g := hf.indicator (open_units I).measurableSet
  let q := (cone I).indicator (orbitMean g ∘ base)
  have hq : Measurable q :=
    ((orbit_measurable hm).comp (base_measurable I)).indicator (cone_open I).measurableSet
  have hq₀ : ∀ C, q C ≠ 0 → C ∈ cone I := fun _ h => Set.mem_of_indicator_ne_zero h
  have he (K : CMatrix I) : orbitMean g K = q (gram K) := by
    by_cases hk : IsUnit K
    · rw [show q (gram K) = orbitMean g (base (gram K)) from
        Set.indicator_of_mem (gram_mem hk) _]
      exact (orbit_congr hk (base_gram (gram_mem hk))).symm
    have h : gram K ∉ cone I := fun hh =>
      hk (Wirtinger.gram_unit (show (gram K).val.PosDef from hh).isUnit)
    have hz (U : Rotation I) : g (U.val * K) = 0 := by
      apply Set.indicator_of_notMem
      exact fun hm' => h ((rotation_gram U K) ▸ gram_mem hm')
    simp [orbitMean, hz, q, h]
  rw [← lintegral_indicator (open_units I).measurableSet, ← flat_average ν hm]
  simp_rw [he, flat_gram ν η hq hq₀, q, lintegral_indicator (cone_open I).measurableSet]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (cone_open I).measurableSet] with C hc
  dsimp only [Function.comp_apply, orbitMean]
  apply lintegral_congr
  intro U
  have hu : U.val * base C ∈ sf := by
    apply Wirtinger.gram_unit
    change IsUnit (gram _).val
    rw [rotation_gram, base_gram hc]
    exact (show C.val.PosDef from hc).isUnit
  unfold g
  rw [Set.indicator_of_mem hu, base, ite_eq_left hc]

end QuantumSwitch.Accuracy.Score.Polar
