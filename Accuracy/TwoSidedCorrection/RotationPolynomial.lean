import Accuracy.TwoSidedCorrection.LatePolynomial

/-!
# Sender compression of the unnormalized numerator

The estimated rotation uses p, while q is the ideal range projection on
the right, after contraction of the early program. Neither commutation
nor idempotence of p is needed in this identity.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α σ r γ : Type*} [Fintype ι] [Fintype α] [Fintype σ] [Fintype r] [Fintype γ]
  [DecidableEq ι] [DecidableEq α] [DecidableEq σ] [DecidableEq r] [DecidableEq γ]

def rotationPolynomial (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    (p q : Matrix (ι × α) (ι × α) ℂ) :=
  let A := correction α r H
  let P := withPorts σ r p
  let Q := withPorts σ r q
  let J := append (ι := ι) (α := α) χ
  numerator₂ (generator A P) (secondGenerator A P) Jᴴ (Jᴴ * A) J (Q * A * J)

omit [Fintype γ] [DecidableEq γ] in
theorem rotationPolynomial_mul (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    (p q : Matrix (ι × α) (ι × α) ℂ) (V : Matrix (ι × α) γ ℂ) :
    let A := correction α r H
    let P := withPorts σ r p
    let Q := withPorts σ r q
    let J := append (ι := ι) (α := α) χ
    rotationPolynomial χ H p q * V =
      numerator₂ (generator A P) (secondGenerator A P) Jᴴ (Jᴴ * A) (J * V)
        (Q * A * (J * V)) := by
  simp only [rotationPolynomial, numerator₂, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]

theorem compressed_quadratic (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    (p q : Matrix (ι × α) (ι × α) ℂ) :
    let A := correction α r H
    let P := withPorts σ r p
    let Q := withPorts σ r q
    let J := append (ι := ι) (α := α) χ
    let G := generator A P
    Jᴴ * A * G * J + Jᴴ * secondGenerator A P * J +
      (2⁻¹ : ℂ) • (Jᴴ * G * G * J) + Jᴴ * A * (Q * A * J) + Jᴴ * G * (Q * A * J) =
      rotationQuadratic (insertionMap χ H) p q := by
  intro A P Q J G
  have hp (X : Matrix ((ι × α × σ) × r) (ι × α) ℂ) : p * (Jᴴ * X) = Jᴴ * (P * X) := by
    rw [← Matrix.mul_assoc, ← withPorts_append_adjoint, Matrix.mul_assoc]
  have hk : J * p = P * J := (withPorts_append p _).symm
  simp only [rotationQuadratic, G, generator, secondGenerator, insertionMap, ← withPorts_mul,
    withPorts_one, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    hp, hk, A, P, Q, J]
  rw [sub_sub_sub_comm]

namespace ResourceMoments

variable {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ} (m : ResourceMoments χ H h μ)

include m

theorem generator_mean (p : Matrix (ι × α) (ι × α) ℂ) :
    (append (ι := ι) (α := α) χ)ᴴ * generator (correction α r H) (withPorts σ r p) *
      append (ι := ι) (α := α) χ = 0 := by
  rw [generator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _
    (withPorts σ r p), withPorts_append, ← Matrix.mul_assoc, m.average, ← Matrix.mul_assoc,
    withPorts_append_adjoint, Matrix.mul_assoc p, Matrix.mul_assoc p, m.average,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, sub_self]

theorem rotationPolynomial_eq (p q : Matrix (ι × α) (ι × α) ℂ) :
    rotationPolynomial χ H p q =
      1 + (-h : ℂ) • (1 + q) + rotationQuadratic (insertionMap χ H) p q := by
  rw [rotationPolynomial, numerator₂, compressed_quadratic, append_isometry _ m.normalized,
    m.average, m.generator_mean, add_zero]
  have hq : (append χ)ᴴ * (withPorts σ r q * correction α r H * append χ) =
      (-h : ℂ) • q := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, withPorts_append_adjoint, Matrix.mul_assoc q,
      Matrix.mul_assoc q, m.average, Matrix.mul_smul, Matrix.mul_one]
  rw [hq, smul_add]

end ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
