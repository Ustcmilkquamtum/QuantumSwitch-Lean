import Accuracy.TwoSidedCorrection.Ideal
import Accuracy.TwoSidedCorrection.EdgeEstimates

/-!
# The ideal two-sided correction with explicit constants

For (96) the only resource estimates needed, besides the normalized second
moment, are the three bounds on HJ, H²J and HPHJ. The first two follow from
the scalar second and fourth moments. The third is the P instance of (89).
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

omit [DecidableEq α] in
/-- Rectangular form of the scalar moment identity. -/
theorem compressed_square_norm (A : Matrix α α ℂ) (J : Matrix α β ℂ)
    (ha : Aᴴ = A) {s : ℝ} (hs : 0 ≤ s) (hm : Jᴴ * (A * A) * J = (s : ℂ) • (1 : Matrix β β ℂ)) :
    ‖A * J‖ ^ 2 ≤ s := by
  have he : (A * J)ᴴ * (A * J) = (s : ℂ) • (1 : Matrix β β ℂ) := by
    rw [conjTranspose_mul, ha]
    simpa only [Matrix.mul_assoc] using hm
  rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, he, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg hs]
  exact mul_le_of_le_one_right hs (opNorm_one_le β)

/-- In the exact case the projection squares to itself. This saves the
third instance of the mixed-moment bound in the general edge estimates. -/
theorem ideal_edge_estimates (H P : Matrix α α ℂ) (J : Matrix α β ℂ) (V : Matrix β γ ℂ)
    (hh : Hᴴ = H) (hH : ‖H‖ ≤ 4) (hp : Pᴴ = P) (hP : P * P = P)
    (hV : Vᴴ * V = 1) (hint : P * J = J * (V * Vᴴ))
    {u w : ℝ} (h1 : ‖H * J‖ ≤ u) (h2 : ‖H * (H * J)‖ ≤ w)
    (hmix : ‖H * (P * (H * J))‖ ≤ w) :
    EdgeBounds (generator H P) (secondGenerator H P) Jᴴ (Jᴴ * H) (J * V)
      (P * H * (J * V)) (4 * u) (81 * w) := by
  have hpp := opNorm_le_one_of_projection P hp hP
  have hv := opNorm_le_one_of_isometry hV
  have hvv : ‖V * Vᴴ‖ ≤ 1 := by
    refine (left_contraction hv _).trans ?_
    rwa [l2_opNorm_conjTranspose]
  have hb : InsertionBounds H P J u w :=
    ⟨h1, h2, hmix, by rw [← Matrix.mul_assoc P P, hP]; exact hmix⟩
  refine rotation_edges hH (hpp.trans (by norm_num)) (hvv.trans (by norm_num)) hh hp hint hv hb
    ?_ ?_ ?_
  · rw [← Matrix.mul_assoc (P * H) J, Matrix.mul_assoc P H J]
    exact (right_contraction hv _).trans ((left_contraction hpp _).trans
      (h1.trans (by linarith [norm_nonneg (H * J)])))
  · simpa only [Matrix.mul_assoc] using (right_contraction hv _).trans hmix
  · simpa only [Matrix.mul_assoc] using (right_contraction hv _).trans hb.squared

/-- The full cubic estimate of (96), uniform in all dimensions. -/
theorem ideal_bound [Nonempty α] (H P : Matrix α α ℂ) (J : Matrix α β ℂ)
    (V : Matrix β γ ℂ) (hh : Hᴴ = H) (hH : ‖H‖ ≤ 4) (hp : Pᴴ = P) (hP : P * P = P)
    (hJ : Jᴴ * J = 1) (hV : Vᴴ * V = 1) (hint : P * J = J * (V * Vᴴ))
    (hm : Jᴴ * ((1 + H) * (1 + H)) * J = 1)
    {t C : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hC : 0 ≤ C)
    (h1 : ‖H * J‖ ≤ C * t) (h2 : ‖H * (H * J)‖ ≤ C * t ^ 2)
    (hmix : ‖H * (P * (H * J))‖ ≤ C * t ^ 2) (hsmall : 81 * C * t ^ 2 ≤ 1 / 2) :
    let D := J * V
    let R := idealGram H P D
    ‖Jᴴ * (1 + H) * NormedSpace.exp (generator H P + secondGenerator H P) *
        (P * (1 + H) * D) * normalizer R - V‖ ≤
      (18 + 6 * Real.exp 144 * (1 + 2 * 144)) * (81 * C) ^ 2 * t ^ 3 := by
  have hv := opNorm_le_one_of_isometry hV
  have hδ : ‖H * (J * V)‖ ^ 2 ≤ 81 * C * t ^ 2 := by
    rw [← Matrix.mul_assoc]
    refine (pow_le_pow_left₀ (norm_nonneg _) (right_contraction hv _) 2).trans ?_
    rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_mul, hh, Matrix.mul_assoc]
    have hj : ‖Jᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact opNorm_le_one_of_isometry hJ
    refine (left_contraction hj _).trans (h2.trans ?_)
    linarith only [show 0 ≤ C * t ^ 2 by positivity]
  have h1' : ‖H * J‖ ≤ (81 * C * t) / 4 :=
    h1.trans (by linarith only [show 0 ≤ C * t by positivity])
  have he := ideal_edge_estimates H P J V hh hH hp hP hV hint h1' h2 hmix
  rw [show 4 * (81 * C * t / 4) = 81 * C * t by ring, ← mul_assoc (81 : ℝ)] at he
  exact ideal_amplitude H P J V hh hP hp hJ hV hint hm ht ht1 (by positivity) hδ hsmall he
    (rotation_generator_bound hH ((opNorm_le_one_of_projection P hp hP).trans (by norm_num)))

end

end QuantumSwitch.Accuracy.TwoSided
