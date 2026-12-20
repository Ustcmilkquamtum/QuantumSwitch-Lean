import Accuracy.TwoSidedCorrection.RotationPolynomial
import Accuracy.TwoSidedCorrection.EstimatedEdges

/-!
# Replacing the late rotation by its ideal second-order polynomial

The two quantitative assumptions on the clipped estimator are precisely
the estimates proved for the swap program. The late-program isometry acts
only on external auxiliary systems and may enlarge them arbitrarily.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α β σ r : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq r]

def rotation (H : Blocks ι σ) (r : Type*) [Fintype r] [DecidableEq r]
    (p : Matrix (ι × α) (ι × α) ℂ) :=
  let A := correction α r H
  let P := withPorts σ r p
  NormedSpace.exp (generator A P + secondGenerator A P)

def rotated (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    (p q : Matrix (ι × α) (ι × α) ℂ) :=
  let A := correction α r H
  let J := append (ι := ι) (α := α) χ
  (Jᴴ + Jᴴ * A) * rotation H r p * (J + withPorts σ r q * A * J)

namespace ResourceMoments

variable {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ} (m : ResourceMoments χ H h μ)

include m

theorem rotated_remainder [Nonempty ((ι × β × σ) × r)]
    {p q : Matrix (ι × β) (ι × β) ℂ} (hp : ‖p‖ ≤ 2) (hP : pᴴ = p) (hq : ‖q‖ ≤ 1)
    {t b : ℝ} (hb : MomentRate h μ t b) :
    ‖rotated χ H p q - rotationPolynomial χ H p q‖ ≤ cubicCoefficient b * t ^ 3 := by
  have h₁ := opNorm_one_le (ι × β)
  have hr := m.estimated_remainder hp hP h₁ (hq.trans (by norm_num))
    (h₁.trans (by norm_num)) hb
  simpa only [rotated, rotation, rotationPolynomial, exterior, Matrix.mul_one, Matrix.mul_assoc]
    using hr

theorem rotationPolynomial_mean {e : Matrix β α ℂ} (he : eᴴ * e = 1)
    {p Q : Matrix (ι × β) (ι × β) ℂ} {q : Matrix (ι × α) (ι × α) ℂ}
    (hp : ‖p‖ ≤ 2) (hp' : pᴴ = p) (hQ : ‖Q‖ ≤ 1) (hQ' : Qᴴ = Q)
    (hq : ‖q‖ ≤ 1) (hq' : qᴴ = q)
    (hi : Q * spectator ι e = spectator ι e * q)
    {t : ℝ} (ht : 0 ≤ t)
    (hr : ‖p * spectator ι e - spectator ι e * q‖ ^ 2 ≤ t)
    (hb : ‖(spectator ι e)ᴴ * (p * spectator ι e - spectator ι e * q)‖ ≤ t) :
    let E := spectator ι e
    ‖Eᴴ * rotationPolynomial χ H p Q * E - rotationPolynomial χ H q q‖ ≤ 162 * h * t := by
  intro E
  have hi' : Eᴴ * Q = q * Eᴴ := by
    simpa only [conjTranspose_mul, hQ', hq', E] using congrArg Matrix.conjTranspose hi
  have he' : Eᴴ * E = 1 := spectator_isometry he
  have hq₀ := ProgramComparison.exact_pair he' (Real.sqrt_nonneg t) hQ hq hi hi'
  have hp₀ := ProgramComparison.hermitian he' (Real.sqrt_nonneg t) hp (hq.trans (by norm_num))
    hp' hq' (by rwa [Real.sq_sqrt ht]) (by rwa [Real.sq_sqrt ht]) (by norm_num)
  have h := (m.rotationQuadratic_comparison he (Real.sqrt_nonneg t) hp₀ hq₀).bias
  rw [Real.sq_sqrt ht] at h
  have h₀ : Eᴴ * Q * E = q := by rw [hi', Matrix.mul_assoc, he', Matrix.mul_one]
  rw [m.rotationPolynomial_eq, m.rotationPolynomial_eq, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, he', Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, he', h₀, add_sub_add_left_eq_sub]
  exact h

/-- The late comparison in the proof of (108), before the early
normalization term is put back. -/
theorem late_error [Nonempty ((ι × β × σ) × r)] {e : Matrix β α ℂ} (he : eᴴ * e = 1)
    {p Q : Matrix (ι × β) (ι × β) ℂ} {q : Matrix (ι × α) (ι × α) ℂ}
    (hp : ‖p‖ ≤ 2) (hp' : pᴴ = p) (hQ : ‖Q‖ ≤ 1) (hQ' : Qᴴ = Q)
    (hq : ‖q‖ ≤ 1) (hq' : qᴴ = q)
    (hi : Q * spectator ι e = spectator ι e * q)
    {t b : ℝ} (hb : MomentRate h μ t b)
    (hr : ‖p * spectator ι e - spectator ι e * q‖ ^ 2 ≤ t)
    (hbias : ‖(spectator ι e)ᴴ * (p * spectator ι e - spectator ι e * q)‖ ≤ t) :
    let E := spectator ι e
    ‖Eᴴ * rotated χ H p Q * E - rotationPolynomial χ H q q‖ ≤
      cubicCoefficient b * t ^ 3 + 162 * h * t := by
  intro E
  have h₁ : ‖E‖ ≤ 1 := opNorm_le_one_of_isometry (spectator_isometry he)
  have h₂ : ‖Eᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Eᴴ * rotationPolynomial χ H p Q * E) _).trans
    (add_le_add ?_ (m.rotationPolynomial_mean he hp hp' hQ hQ' hq hq' hi hb.nonneg hr hbias))
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (right_contraction h₁ _).trans ((left_contraction h₂ _).trans
    (m.rotated_remainder hp hp' hQ hb))

end ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
