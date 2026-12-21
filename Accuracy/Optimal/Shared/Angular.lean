import QuantumSwitch.Gaussian.Polar
import QuantumSwitch.Gaussian.SquareMean
import Accuracy.Optimal.Shared.MarkedWick

/-!
# Radial and angular factors of a standard complex vector

We use a Haar column as the unit direction. The argument only needs
existence of a unitary matching two vectors of equal length.
-/

open Matrix MeasureTheory QIT
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Haar

variable {T : Type} [Fintype T] [DecidableEq T]

def direction (i : T) (U : Frame T) : T → ℂ := fun j => U.val j i

@[fun_prop] theorem direction_continuous (i : T) : Continuous (direction i) :=
  continuous_pi fun j => continuous_subtype_val.matrix_elem j i

theorem direction_mul (i : T) (U V : Frame T) :
    direction i (U * V) = U.val *ᵥ direction i V := rfl

theorem direction_unit (i : T) (U : Frame T) : lengthSq (direction i U) = 1 := by
  apply Complex.ofReal_injective
  rw [lengthSq_inner,Complex.ofReal_one]
  have hu : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  change (U.valᴴ * U.val) i i = 1
  rw [hu,Matrix.one_apply_eq]

theorem rotate_direction (i : T) (x : T → ℂ) :
    ∃ U : Frame T, x = Real.sqrt (lengthSq x) • direction i U := by
  let u := Real.sqrt (lengthSq x) • direction i 1
  let M : Matrix T Unit ℂ := Matrix.of fun a _ => u a
  let N : Matrix T Unit ℂ := Matrix.of fun a _ => x a
  have hu : lengthSq u = lengthSq x := by
    unfold u
    simp [lengthSq,Real.norm_eq_abs,mul_pow,← Finset.mul_sum,
      show (∑ j, ‖direction i 1 j‖^2) = 1 from direction_unit i 1]
    exact Real.sq_sqrt (lengthSq_nonneg x)
  have h : Mᴴ * M = Nᴴ * N := by
    ext a b
    change (star u ⬝ᵥ u) = star x ⬝ᵥ x
    rw [← lengthSq_inner,← lengthSq_inner,hu]
  obtain ⟨U,hU⟩ := same_gram h
  have he : x = U.val *ᵥ u := funext fun a => congrArg (fun Q => Q a ()) hU
  unfold u at he
  rw [mulVec_smul,← direction_mul,mul_one] at he
  exact ⟨U,he⟩

theorem rotate_standard (U : Frame T) :
    MeasurePreserving (fun x : T → ℂ => U.val *ᵥ x) (standard T) (standard T) := by
  have h₁ : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have h₂ : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  let e : (T → ℂ) ≃ₗ[ℝ] (T → ℂ) := {
    toFun := fun x => U.val *ᵥ x
    invFun := fun x => U.valᴴ *ᵥ x
    left_inv := fun _ => by simp only [mulVec_mulVec,h₁,one_mulVec]
    right_inv := fun _ => by simp only [mulVec_mulVec,h₂,one_mulVec]
    map_add' := fun _ _ => mulVec_add _ _ _
    map_smul' := fun _ _ => mulVec_smul _ _ _ }
  exact preserve e (lengthSq_iso _ h₁)

variable [Nonempty T]

def vectorPolar (i : T) (z : Frame T × (T → ℂ)) : T → ℂ :=
  Real.sqrt (lengthSq z.2) • direction i z.1

omit [Nonempty T] in
@[fun_prop] theorem vectorPolar_continuous (i : T) : Continuous (vectorPolar i) := by
  unfold vectorPolar lengthSq
  fun_prop

theorem vectorPolar_preserving (i : T) :
    MeasurePreserving (vectorPolar i)
       ((unitaryHaarMeasure (a := T)).prod (standard T)) (standard T) := by
  let μ := unitaryHaarMeasure (a := T)
  let ν := standard T
  let g := fun z : Frame T × (T → ℂ) => z.1.val *ᵥ z.2
  have hg : Measurable g := by
    have hc : Continuous g := by
      apply continuous_pi
      intro a
      exact continuous_finsetSum _ fun b _ => ((continuous_subtype_val.comp continuous_fst).matrix_elem a b).mul
        ((continuous_apply b).comp continuous_snd)
    exact hc.measurable
  have hp := (vectorPolar_continuous i).measurable
  refine ⟨hp,?_⟩
  ext s hs
  rw [Measure.map_apply hp hs]
  change (μ.prod ν) (vectorPolar i ⁻¹' s) = ν s
  trans (μ.prod ν) (g ⁻¹' s)
  · rw [Measure.prod_apply_symm (hp hs),Measure.prod_apply_symm (hg hs)]
    refine lintegral_congr fun x => ?_
    obtain ⟨U,hU⟩ := rotate_direction i x
    let _ := haar_right_inv (E := T)
    have ht : MeasurableSet ((fun V => (V,x)) ⁻¹' vectorPolar i ⁻¹' s) :=
      (measurable_id.prodMk measurable_const) (hp hs)
    refine ((measurePreserving_mul_right μ U).measure_preimage ht.nullMeasurableSet).symm.trans ?_
    have he (V : Frame T) : vectorPolar i (V*U,x) = g (V,x) := by
      unfold vectorPolar g
      rw [direction_mul,← mulVec_smul,← hU]
    congr 1
    exact Set.ext fun V => iff_of_eq (congrArg (· ∈ s) (he V))
  rw [Measure.prod_apply (hg hs)]
  have he (U : Frame T) : ν (Prod.mk U ⁻¹' g ⁻¹' s) = ν s := by
    have hm := rotate_standard U
    exact (Measure.map_apply hm.measurable hs).symm.trans (by rw [hm.map_eq])
  simp only [he,lintegral_const,measure_univ,mul_one]

end QuantumSwitch.Accuracy.Optimal.Shared
