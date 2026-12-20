import Accuracy.Lower.Frame.MatrixBounds
import QIT.Util.Matrix.PosSqrt

/-!
# Positive matrices and lower bounds on singular values

An elementary energy lower bound makes a Gram matrix invertible.
Applied to the positive square root it also controls the operator
norm of the inverse filter.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate

variable {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix Y X ℂ} {a : ℝ}

theorem weight_positive {v : X → ℂ} (hv : v ≠ 0) : 0 < weight v := by
  rw [← weight_l2]
  exact sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hv))

theorem Bound.norm_le [DecidableEq X] (h : Bound (a^2) M) (ha : 0 ≤ a) : ‖M‖ ≤ a := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  change ‖(EuclideanSpace.equiv Y ℂ).symm (M *ᵥ v.ofLp)‖ ^ 2 ≤
    a^2 * ‖(EuclideanSpace.equiv X ℂ).symm v.ofLp‖^2
  rw [weight_l2,weight_l2]
  exact h _

theorem gram_energy (M : Matrix Y X ℂ) (v : X → ℂ) :
    overlap v ((Mᴴ * M) *ᵥ v) = (weight (M *ᵥ v) : ℂ) := by
  rw [← Matrix.mulVec_mulVec,adjoint_pair,Matrix.conjTranspose_conjTranspose,overlap_self]

theorem positive_energy {G : CMatrix X} (hG : G.IsHermitian) (ha : 0 < a)
    (h : ∀ v, a * weight v ≤ (overlap v (G *ᵥ v)).re) : G.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hG, fun v hv => ?_⟩
  change 0 < overlap v (G *ᵥ v)
  have he : overlap v (G *ᵥ v) = conj (overlap v (G *ᵥ v)) := by
    rw [← overlap_flip, adjoint_pair, hG.eq]
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  exact Complex.pos_iff.mpr ⟨(mul_pos ha (weight_positive hv)).trans_le (h v),
    by linarith only [hi]⟩

theorem gram_positive (ha : 0 < a) (h : ∀ v, a * weight v ≤ weight (M *ᵥ v)) :
    (Mᴴ * M).PosDef := by
  apply positive_energy (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian ha
  intro v
  rw [gram_energy,Complex.ofReal_re]
  exact h v

theorem root_control [DecidableEq X] {G : CMatrix X} (hG : G.IsHermitian)
    (h : ∀ v, (1/4) * weight v ≤ (overlap v (G *ᵥ v)).re) :
    let L := psdSqrt G
    Lᴴ * L = G ∧ L⁻¹ * L = 1 ∧ ‖L⁻¹‖ ≤ 2 := by
  let L := psdSqrt G
  have hp := positive_energy hG (by norm_num : 0 < (1:ℝ)/4) h
  have he : L * L = G := psdSqrt_mul_self_of_posSemidef hp.posSemidef
  have hg : Lᴴ * L = G := by rw [(psdSqrt_isHermitian G).eq,he]
  have hd : IsUnit L.det := by
    have hi := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
    rw [← he, Matrix.det_mul] at hi
    exact isUnit_of_mul_isUnit_left hi
  refine ⟨hg, Matrix.nonsing_inv_mul _ hd, ?_⟩
  apply Bound.norm_le _ (by norm_num : (0:ℝ) ≤ 2)
  intro v
  have hv := h (L⁻¹ *ᵥ v)
  rw [← hg, gram_energy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec,
    Complex.ofReal_re] at hv
  change weight (L⁻¹ *ᵥ v) ≤ _
  linarith only [hv]

end QuantumSwitch.Accuracy.Lower.Frame
