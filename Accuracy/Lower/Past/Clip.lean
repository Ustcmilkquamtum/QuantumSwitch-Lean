import Accuracy.Lower.Past.Slice

/-!
# A contraction implementing the quadratic form x/(1+x)
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open scoped ComplexOrder MatrixOrder

variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V]
  (A : (U → ℂ) →ₗ[ℂ] (V → ℂ))

def best : Module.End ℂ (U → ℂ) :=
  Matrix.toLin' (1 + (LinearMap.toMatrix' A)ᴴ * LinearMap.toMatrix' A)⁻¹

def clip : (U → ℂ) →ₗ[ℂ] (U ⊕ V → ℂ) where
  toFun u := Sum.elim (u - best A u) (A (best A u))
  map_add' u v := by
    funext i
    cases i <;> simp [sub_add_sub_comm]
  map_smul' z u := by
    funext i
    cases i <;> simp [mul_sub]

theorem best_eq (u : U → ℂ) :
    u - best A u = (LinearMap.toMatrix' A)ᴴ *ᵥ A (best A u) := by
  let M := LinearMap.toMatrix' A
  have hp : (1 + Mᴴ * M).PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)
  have h : (1 + Mᴴ * M) *ᵥ best A u = u := by
    change (1 + Mᴴ * M) *ᵥ ((1 + Mᴴ * M)⁻¹ *ᵥ u) = u
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      hp.isUnit),Matrix.one_mulVec]
  rw [Matrix.add_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec] at h
  unfold M at h
  rw [LinearMap.toMatrix'_mulVec] at h
  exact sub_eq_iff_eq_add'.mpr h.symm

theorem clip_weight (u : U → ℂ) :
    weight (clip A u) = weight (u-best A u) + weight (A (best A u)) := by
  simp only [weight,Fintype.sum_sum_type,clip,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inl,
    Sum.elim_inr]

theorem clip_pair (u v : U → ℂ) :
    overlap v (u-best A u) = overlap (A v) (A (best A u)) := by
  rw [best_eq,adjoint_pair,Matrix.conjTranspose_conjTranspose,LinearMap.toMatrix'_mulVec]

theorem clip_value (u : U → ℂ) :
    (overlap u (u-best A u)).re = weight (clip A u) := by
  have he := overlap_sub_left u (best A u) (u-best A u)
  rw [overlap_self,clip_pair A u (best A u),overlap_self] at he
  rw [eq_add_of_sub_eq he.symm,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,clip_weight]

theorem clip_bound (u : U → ℂ) : weight (clip A u) ≤ weight u := by
  have h := overlap_re_le u (u-best A u)
  rw [clip_value] at h
  linarith only [h,clip_weight A u,weight_nonneg (A (best A u))]

theorem clip_dominated (u : U → ℂ) : weight (clip A u) ≤ weight (A u) := by
  have h := overlap_re_le (A u) (A (best A u))
  rw [← clip_pair,clip_value] at h
  linarith only [h,clip_weight A u,weight_nonneg (u - best A u)]

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
