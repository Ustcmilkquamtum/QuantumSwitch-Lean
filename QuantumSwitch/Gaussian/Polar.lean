import QuantumSwitch.Gaussian.Rotation
import QuantumSwitch.Haar.InputOrbit

/-!
# Independent radial and angular variables for rectangular Gaussian data

First rotate a standard matrix by an independent Haar unitary. For each
fixed matrix a Gram identity supplies an extension, which can be absorbed
in that unitary by right invariance. This works even at deficient rank.
-/

open MeasureTheory Matrix QIT QuantumSwitch.Haar
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {E K : Type} [Fintype E] [Fintype K] [DecidableEq K]

def radiusMat (x : E × K → ℂ) : Matrix K K ℂ := CFC.sqrt ((array x)ᴴ * array x)

theorem radiusMat_nonneg (x : E × K → ℂ) : 0 ≤ radiusMat x := CFC.sqrt_nonneg _

theorem radiusMat_star (x : E × K → ℂ) : (radiusMat x)ᴴ = radiusMat x :=
  (radiusMat_nonneg x).posSemidef.isHermitian

theorem radiusMat_sq (x : E × K → ℂ) : radiusMat x * radiusMat x = (array x)ᴴ * array x :=
  CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self _).nonneg

@[fun_prop] theorem radiusMat_continuous : Continuous (radiusMat (E := E) (K := K)) :=
  CFC.continuousOn_sqrt.comp_continuous
    (array_continuous.matrix_conjTranspose.matrix_mul array_continuous)
    (fun x => (posSemidef_conjTranspose_mul_self (array x)).nonneg)

theorem radiusMat_right (x : E × K → ℂ) (U : Frame K) :
    radiusMat (entries (array x * U.val)) = U.valᴴ * radiusMat x * U.val := by
  have hu : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  apply CFC.sqrt_unique
  · rw [array_entries,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.val,hu,Matrix.one_mul,← Matrix.mul_assoc (radiusMat x),radiusMat_sq]
    rw [Matrix.mul_assoc]
  exact ((radiusMat_nonneg x).posSemidef.conjTranspose_mul_mul_same U.val).nonneg

variable [DecidableEq E] (ι : K ↪ E)

theorem factorization (x : E × K → ℂ) : ∃ U : Frame E, array x = cols ι U * radiusMat x := by
  have h : (cols ι 1 * radiusMat x)ᴴ * (cols ι 1 * radiusMat x) = (array x)ᴴ * array x := by
    rw [conjTranspose_mul,radiusMat_star,Matrix.mul_assoc,← Matrix.mul_assoc (cols ι 1)ᴴ,
      cols_iso,one_mul,radiusMat_sq]
  obtain ⟨U,hU⟩ := same_gram h
  exact ⟨U,by rw [hU,← Matrix.mul_assoc,base_cols]⟩

abbrev PolarSpace (E K : Type) [Fintype E] [DecidableEq E] := Frame E × (E × K → ℂ)

def polar (z : PolarSpace E K) : E × K → ℂ := entries (cols ι z.1 * radiusMat z.2)

@[fun_prop] theorem polar_continuous : Continuous (polar ι) :=
  entries_continuous.comp (((continuous_cols ι).comp continuous_fst).matrix_mul
    (radiusMat_continuous.comp continuous_snd))

variable [Nonempty E]

theorem polar_preserving : MeasurePreserving (polar ι)
    ((unitaryHaarMeasure (a := E)).prod (standard (E × K))) (standard (E × K)) := by
  let μ := unitaryHaarMeasure (a := E)
  let ν := standard (E × K)
  let g := fun z : PolarSpace E K => entries (z.1.val * array z.2)
  have hg : Measurable g := (entries_continuous.comp
    ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (array_continuous.comp continuous_snd))).measurable
  have hp := (polar_continuous ι).measurable
  refine ⟨hp,?_⟩
  ext s hs
  rw [Measure.map_apply hp hs]
  change (μ.prod ν) (polar ι ⁻¹' s) = ν s
  trans (μ.prod ν) (g ⁻¹' s)
  · rw [Measure.prod_apply_symm (hp hs),Measure.prod_apply_symm (hg hs)]
    refine lintegral_congr fun x => ?_
    obtain ⟨U,hU⟩ := factorization ι x
    let _ := haar_right_inv (E := E)
    have ht : MeasurableSet ((fun V => (V,x)) ⁻¹' polar ι ⁻¹' s) :=
      (measurable_id.prodMk measurable_const) (hp hs)
    refine ((measurePreserving_mul_right μ U).measure_preimage ht.nullMeasurableSet).symm.trans ?_
    simp only [g,polar,Set.preimage_preimage,hU,cols_mul,Matrix.mul_assoc]
  rw [Measure.prod_apply (hg hs)]
  have he (U : Frame E) : ν (Prod.mk U ⁻¹' g ⁻¹' s) = ν s := by
    have hm := left_rotate (J := K) U
    exact (Measure.map_apply hm.measurable hs).symm.trans (by rw [hm.map_eq])
  simp only [he,lintegral_const,measure_univ,mul_one]

end QuantumSwitch.Gaussian
