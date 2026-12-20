import QuantumSwitch.Gaussian.Isotropy

/-! # Isotropic scalar forms and independent rectangular rows -/

open Finset MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace QuantumSwitch.Gaussian

variable {I J : Type} [Fintype I] [Fintype J]

theorem scalar (v : I → ℂ) (hv : lengthSq v = 1) :
    MeasurePreserving (fun x : I → ℂ => ∑ i, x i * v i) (standard I) standardOne := by
  classical
  obtain ⟨a⟩ := (show Nonempty I from by
    by_contra! h
    simp [lengthSq] at hv)
  let w : EuclideanSpace ℂ I := WithLp.toLp 2 (fun i => conj (v i))
  have hw : ‖w‖ = 1 := by
    have h : ‖w‖ ^ 2 = 1 := by
      simpa [w,EuclideanSpace.norm_sq_eq,lengthSq] using hv
    nlinarith [norm_nonneg w]
  have ho : Orthonormal ℂ (({a} : Set I).domRestrict (fun _ => w)) := by
    refine ⟨fun _ => hw,fun i j hj => ?_⟩
    exact (hj (Subsingleton.elim _ _)).elim
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let U : EuclideanSpace ℂ I ≃ₗᵢ[ℝ] EuclideanSpace ℂ I :=
    ⟨b.repr.toLinearEquiv.restrictScalars ℝ, fun y => b.repr.norm_map y⟩
  have h := (measurePreserving_eval (fun _ : I => standardOne) a).comp
    (orthogonal U)
  convert h using 1
  funext x
  change _ = (b.repr (WithLp.toLp 2 x)) a
  rw [OrthonormalBasis.repr_apply_apply,hb a (Set.mem_singleton a),
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [w,dotProduct]

theorem row_law (I J : Type) [Fintype I] [Fintype J] :
    MeasurePreserving (MeasurableEquiv.curry I J ℂ)
      (standard (I × J)) (Measure.pi (fun _ : I => standard J)) := by
  suffices h : MeasurePreserving (MeasurableEquiv.curry I J ℂ).symm
      (Measure.pi (fun _ : I => standard J)) (standard (I × J)) from h.symm
  refine ⟨(MeasurableEquiv.curry I J ℂ).symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  have he : (MeasurableEquiv.curry I J ℂ).symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i => Set.univ.pi fun j => s (i,j)) := by
    ext x
    simp [Set.mem_pi, MeasurableEquiv.coe_curry_symm, Function.uncurry]
  rw [MeasurableEquiv.map_apply,he,Measure.pi_pi,Fintype.prod_prod_type]
  simp only [standard,Measure.pi_pi]

theorem rows (I : Type) [Fintype I] (v : J → ℂ) (hv : lengthSq v = 1) :
    MeasurePreserving (fun x : I × J → ℂ => fun i => ∑ j, x (i,j) * v j)
      (standard (I × J)) (standard I) :=
  (measurePreserving_pi (fun _ : I => standard J) (fun _ => standardOne)
    (fun _ => scalar v hv)).comp (row_law I J)

end QuantumSwitch.Gaussian
