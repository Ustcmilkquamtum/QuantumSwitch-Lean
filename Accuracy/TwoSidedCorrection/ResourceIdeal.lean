import Accuracy.TwoSidedCorrection.ResourceMoments

/-!
# The ideal overlap, from resource moments alone

This specializes the abstract matrix cancellation to the actual lifted
projector V Vᴴ, with the sender and receiver wires of (90). The bound
holds uniformly for every output environment and input space.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary.ResourceMoments

open Matrix Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α γ σ r : Type*} [Fintype ι] [Fintype α] [Fintype γ] [Fintype σ] [Fintype r]
    [DecidableEq ι] [DecidableEq α] [DecidableEq γ] [DecidableEq σ] [DecidableEq r]

/-- Equation (96). The two scalar moment bounds are the only quantitative
hypotheses on the resource beyond (83). -/
theorem ideal [Nonempty ((ι × α × σ) × r)] {H : Blocks ι σ} {χ : Matrix σ r ℂ} {h μ : ℝ}
    (m : ResourceMoments χ H h μ) (V : Matrix (ι × α) γ ℂ) (hv : Vᴴ * V = 1)
    {t C : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hC : 0 ≤ C)
    (hh : 2 * h ≤ (C * t) ^ 2) (hμ : 180 * μ ≤ (C * t ^ 2) ^ 2)
    (hsmall : 81 * C * t ^ 2 ≤ 1 / 2) :
    let J := append (ι := ι) (α := α) χ
    let A := correction α r H
    let P := withPorts σ r (V * Vᴴ)
    let D := J * V
    let R := idealGram A P D
    ‖Jᴴ * (1 + A) * NormedSpace.exp (generator A P + secondGenerator A P) *
        (P * (1 + A) * D) * normalizer R - V‖ ≤
      (18 + 6 * Real.exp 144 * (1 + 2 * 144)) * (81 * C) ^ 2 * t ^ 3 := by
  intro J A P
  have hp₀ : (V * Vᴴ)ᴴ = V * Vᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hP₀ : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul]
  have hp : Pᴴ = P := by rw [show P = withPorts σ r (V * Vᴴ) by rfl, withPorts_adjoint, hp₀]
  have hP : P * P = P := by rw [show P = withPorts σ r (V * Vᴴ) by rfl, withPorts_mul, hP₀]
  have hb : Real.sqrt (180 * μ) ≤ C * t ^ 2 :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,hμ⟩)
  refine ideal_bound A P J V m.hermitian m.norm_correction hp hP
    (append_isometry χ m.normalized) hv (withPorts_append _ _) m.normalized_square ht ht1 hC
    ?_ ?_ ?_ hsmall
  · exact m.single_norm.trans (Real.sqrt_le_iff.mpr ⟨by positivity,hh⟩)
  · exact m.square_norm.trans hb
  · exact (m.double_norm (opNorm_le_one_of_projection _ hp₀ hP₀)).trans hb

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary.ResourceMoments
