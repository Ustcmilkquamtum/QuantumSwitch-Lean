import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Abel

/-!
# Two-sided correction, the noncommutative cancellation

Accuracy note, Draft 2, §S4.C, equations (93)–(96). All of the identities
below are exact. We keep a factor of two in the degree-two term so that the
order of the matrices is visible without any scalar commutations.

The basis type α includes the output of the common isometry, the senders and
the spectator registers. In the compression lemma, J appends the resource
state, V acts on the live input, and P acts on the enlarged output.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq β] [DecidableEq γ]

/-- The first generator in (93). The same polynomial defines the estimated
generator (107), in which the clipped estimator need not be a projection. -/
def generator (H P : Matrix α α ℂ) : Matrix α α ℂ := H * P - P * H

/-- The second generator in (93) and (107). -/
def secondGenerator (H P : Matrix α α ℂ) : Matrix α α ℂ :=
  P * H * P * H - H * P * H * P

theorem generator_antihermitian (H P : Matrix α α ℂ)
    (hH : Hᴴ = H) (hP : Pᴴ = P) :
    (generator H P)ᴴ = -generator H P := by
  simp only [generator, conjTranspose_sub, conjTranspose_mul, hH, hP, neg_sub]

theorem secondGenerator_antihermitian (H P : Matrix α α ℂ)
    (hH : Hᴴ = H) (hP : Pᴴ = P) :
    (secondGenerator H P)ᴴ = -secondGenerator H P := by
  simp only [secondGenerator, conjTranspose_sub, conjTranspose_mul, hH, hP,
    neg_sub, Matrix.mul_assoc]

/-- The correction at the input is Vᴴ H V and has no environment register. -/
theorem input_correction [DecidableEq α] (H : Matrix α α ℂ) (V : Matrix α β ℂ)
    (hV : Vᴴ * V = 1) :
    V * (1 + Vᴴ * H * V) = (V * Vᴴ) * (1 + H) * V := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.mul_assoc, hV]

theorem first_order_split (H : Matrix α α ℂ) (V : Matrix α β ℂ)
    (hV : Vᴴ * V = 1) :
    generator H (V * Vᴴ) * V + V * (Vᴴ * H * V) = H * V := by
  simp only [generator, Matrix.sub_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_add_cancel]

/-- The degree-one part of the numerator in (95), before restricting on the
right to the image of V. -/
def linearTerm (H P : Matrix α α ℂ) : Matrix α α ℂ :=
  H * P + generator H P * P + P * H

/-- Twice the degree-two part of the numerator in (95). -/
def doubleQuadratic (H P : Matrix α α ℂ) : Matrix α α ℂ :=
  let A := H * P * H + H * generator H P * P + generator H P * P * H +
    secondGenerator H P * P
  A + A + generator H P * generator H P * P

theorem linearTerm_on_range (H P : Matrix α α ℂ) (hP : P * P = P) :
    linearTerm H P * P = H * P + H * P := by
  simp only [linearTerm, generator, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_assoc, hP]
  abel

/-- The first two products in the second-order contribution. -/
theorem system_quadratic_on_range (H P : Matrix α α ℂ) (hP : P * P = P) :
    (H * P * H + H * generator H P * P) * P = H * H * P := by
  simp only [generator, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, hP]
  abel

/-- The perpendicular term created by the first rotation of the input
correction cancels against the second generator. -/
theorem perpendicular_cancellation (H P : Matrix α α ℂ) (hP : P * P = P) :
    (generator H P * P * H + secondGenerator H P * P) * P = 0 := by
  simp only [generator, secondGenerator, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_assoc, hP]
  abel

variable [DecidableEq α]

/-- The second power of the rotation returns into the range. -/
theorem rotation_square_on_range (H P : Matrix α α ℂ) (hP : P * P = P) :
    generator H P * generator H P * P = -(P * H * (1 - P) * H * P) := by
  have merge (X : Matrix α α ℂ) : P * (P * X) = P * X := by
    rw [← Matrix.mul_assoc, hP]
  simp only [generator, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    hP, merge, Matrix.mul_one]
  abel

theorem doubleQuadratic_on_range (H P : Matrix α α ℂ) (hP : P * P = P) :
    doubleQuadratic H P * P =
      H * H * P + H * H * P - P * H * (1 - P) * H * P := by
  let A := H * P * H + H * generator H P * P
  let B := generator H P * P * H
  let C := secondGenerator H P * P
  have h : (A + B + C) * P = H * H * P := by
    rw [add_assoc, Matrix.add_mul, perpendicular_cancellation H P hP, add_zero]
    exact system_quadratic_on_range H P hP
  change (A + B + C + (A + B + C) + generator H P * generator H P * P) * P = _
  rw [Matrix.add_mul, Matrix.add_mul, h, Matrix.mul_assoc _ P P, hP,
    rotation_square_on_range H P hP, ← sub_eq_add_neg]

omit [Fintype β] in
/-- (94), including the replacement of the Gram matrix of the projected
preparation by the deficit in the orthogonal complement. -/
theorem preparation_gram (H P : Matrix α α ℂ) (D : Matrix α β ℂ)
    (hleft : Dᴴ * P = Dᴴ) (hright : P * D = D)
    (hmoment : Dᴴ * ((1 + H) * (1 + H)) * D = 1) :
    Dᴴ * ((1 + H) * P * (1 + H)) * D =
      1 - Dᴴ * (H * (1 - P) * H) * D := by
  have haux : Dᴴ * ((1 + H) * (1 - P) * (1 + H)) * D =
      Dᴴ * (H * (1 - P) * H) * D := by
    have hL : Dᴴ * (1 - P) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hleft, sub_self]
    have hR : (1 - P) * D = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hright, sub_self]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_add Dᴴ, Matrix.mul_one,
      Matrix.add_mul, hL, zero_add]
    simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
      hR, Matrix.mul_zero, zero_add]
  have heq : (1 + H) * P * (1 + H) =
      (1 + H) * (1 + H) - (1 + H) * (1 - P) * (1 + H) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, sub_sub_cancel]
  rw [heq, Matrix.mul_sub, Matrix.sub_mul, hmoment, haux]

/-- The doubled sum of the compressed linear and quadratic terms equals
V(R − 1). Only the normalized moment and the intertwining of the projector
with the resource embedding J are used. The tail of the exponential series
is estimated separately. -/
theorem compressed_second_order (H P : Matrix α α ℂ) (J : Matrix α β ℂ)
    (V : Matrix β γ ℂ) (hP : P * P = P) (hp : Pᴴ = P)
    (hJ : Jᴴ * J = 1) (hV : Vᴴ * V = 1)
    (hint : P * J = J * (V * Vᴴ)) (hm : Jᴴ * ((1 + H) * (1 + H)) * J = 1) :
    let D := J * V
    let R := Dᴴ * ((1 + H) * P * (1 + H)) * D
    Jᴴ * (linearTerm H P + linearTerm H P + doubleQuadratic H P) * D =
      V * (R - 1) := by
  let D := J * V
  have hPD : P * D = D := by
    unfold D
    rw [← Matrix.mul_assoc, hint]
    simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hDP : Dᴴ * P = Dᴴ := by
    simpa only [conjTranspose_mul, hp] using congrArg Matrix.conjTranspose hPD
  have hJP : Jᴴ * P = V * Vᴴ * Jᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hp] using
      congrArg Matrix.conjTranspose hint
  have hmoment : Dᴴ * ((1 + H) * (1 + H)) * D = 1 := by
    unfold D
    rw [conjTranspose_mul]
    simpa only [Matrix.mul_assoc, Matrix.one_mul] using
      (congrArg (fun A : Matrix β β ℂ => Vᴴ * A * V) hm).trans (by rw [Matrix.mul_one, hV])
  have h0 : Jᴴ * (H + H + H * H) * D = 0 := by
    have h : Jᴴ * (H + H + H * H) * J = 0 := by
      have eq : (1 + H) * (1 + H) = 1 + (H + H + H * H) := by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul]
        abel
      rw [eq, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hJ] at hm
      exact add_left_cancel (hm.trans (add_zero _).symm)
    unfold D
    rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  have hpoly :
      (linearTerm H P + linearTerm H P + doubleQuadratic H P) * D =
        (H + H + H * H) * D + (H + H + H * H) * D - P * (H * (1 - P) * H) * D := by
    conv_lhs => rhs; rw [← hPD]
    rw [← Matrix.mul_assoc, Matrix.add_mul,
      Matrix.add_mul (linearTerm H P) (linearTerm H P) P,
      linearTerm_on_range H P hP, doubleQuadratic_on_range H P hP]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hPD]
    abel
  change Jᴴ * _ * D = V * (Dᴴ * ((1 + H) * P * (1 + H)) * D - 1)
  rw [preparation_gram H P D hDP hPD hmoment, Matrix.mul_assoc, hpoly,
    Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc Jᴴ (H + H + H * H) D, h0,
    zero_add, zero_sub, Matrix.mul_assoc P _ D, ← Matrix.mul_assoc Jᴴ P, hJP]
  simp only [D, conjTranspose_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  abel

end

end QuantumSwitch.Accuracy.TwoSided
