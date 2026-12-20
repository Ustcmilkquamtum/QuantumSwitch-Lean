import QIT.Util.Matrix.PosSqrt

/-!
# Functional calculus for the inverse square root on the support

We prove its effect on a rectangular eigenblock, commutation with arbitrary
symmetries, and the support property needed for a completed measurement.
The inverse is taken only on strictly positive eigenvalues.
-/

namespace QuantumSwitch.InverseRoot

open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] {A : CMatrix X}

def value (t : ℝ) : ℂ := if 0 < t then (Real.rpow t (-(1:ℝ)/2) : ℂ) else 0

theorem value_eq (t : ℝ) : value t = ((Real.sqrt t : ℝ) : ℂ)⁻¹ := by
  by_cases ht : 0 < t
  · rw [value, ite_eq_left ht, neg_div]
    change ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = _
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
      Complex.ofReal_inv]
  · rw [value, ite_eq_right ht, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ht)]
    simp

section Spectral

variable (h : A.IsHermitian)

private def U : CMatrix X := h.eigenvectorUnitary
private def D : CMatrix X := Matrix.diagonal (fun i => (h.eigenvalues i : ℂ))
private def R : CMatrix X := Matrix.diagonal (fun i => value (h.eigenvalues i))

private theorem basis_left : star (U h) * U h = 1 := by
  simp [U, Unitary.coe_star_mul_self h.eigenvectorUnitary]

private theorem basis_right : U h * star (U h) = 1 := by
  simp [U]

private theorem spectral : A = U h * D h * star (U h) := by
  simpa [U, D, Function.comp_def, Unitary.conjStarAlgAut_apply] using h.spectral_theorem

private theorem diagonalize : star (U h) * A = D h * star (U h) := by
  calc
    _ = star (U h) * (U h * D h * star (U h)) := congrArg (star (U h) * ·) (spectral h)
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, basis_left, Matrix.one_mul]

private theorem diagonalize_right : A * U h = U h * D h := by
  calc
    _ = U h * D h * star (U h) * U h := congrArg (· * U h) (spectral h)
    _ = _ := by rw [Matrix.mul_assoc, basis_left, Matrix.mul_one]

theorem eigen {t : ℝ} (V : Matrix X Y ℂ) (he : A * V = (t : ℂ) • V) :
    psdInvSqrt A h * V = value t • V := by
  have hz : D h * (star (U h) * V) = (t : ℂ) • (star (U h) * V) := by
    rw [← Matrix.mul_assoc, ← diagonalize h, Matrix.mul_assoc, he, Matrix.mul_smul]
  have hr : R h * (star (U h) * V) = value t • (star (U h) * V) := by
    ext i j
    have e := congrFun (congrFun hz i) j
    rw [D, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at e
    rw [R, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases hz' : (star (U h) * V) i j = 0
    · simp [hz']
    · rw [Complex.ofReal_injective (mul_right_cancel₀ hz' e)]
  change U h * R h * star (U h) * V = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hr, Matrix.mul_smul, ← Matrix.mul_assoc,
    basis_right, Matrix.one_mul]

theorem commute (B : CMatrix X) (hc : Commute A B) : Commute (psdInvSqrt A h) B := by
  let W := star (U h) * B * U h
  have hd : D h * W = W * D h := by
    unfold W
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← diagonalize h, Matrix.mul_assoc _ A,
      hc.eq, Matrix.mul_assoc, Matrix.mul_assoc B, diagonalize_right h]
    simp only [Matrix.mul_assoc]
  have hr : R h * W = W * R h := by
    ext i j
    have e := congrFun (congrFun hd i) j
    rw [D, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (W i j)] at e
    rw [R, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (W i j)]
    by_cases hz : W i j = 0
    · simp [hz]
    · rw [Complex.ofReal_injective (mul_right_cancel₀ hz e)]
  change U h * R h * star (U h) * B = B * (U h * R h * star (U h))
  have eq := congrArg (fun Z => U h * Z * star (U h)) hr
  dsimp only [W] at eq
  have cancel (Z : CMatrix X) : U h * (star (U h) * Z) = Z := by
    rw [← Matrix.mul_assoc, basis_right, Matrix.one_mul]
  simpa only [Matrix.mul_assoc, basis_right, cancel, Matrix.mul_one, Matrix.one_mul] using eq

end Spectral

theorem support_mul (h : A.PosSemidef) :
    psdInvSqrt A h.isHermitian * A * psdInvSqrt A h.isHermitian * A = A := by
  rw [psdInvSqrt_support_eq h]
  let P : CMatrix X := Matrix.diagonal
    (fun i => if 0 < h.isHermitian.eigenvalues i then (1 : ℂ) else 0)
  have hd : P * D h.isHermitian = D h.isHermitian := by
    unfold P D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : 0 < h.isHermitian.eigenvalues i
    · simp [hi]
    · have hz := le_antisymm (le_of_not_gt hi) (h.eigenvalues_nonneg i)
      simp [hz]
  change U h.isHermitian * P * star (U h.isHermitian) * A = A
  rw [Matrix.mul_assoc, diagonalize, ← Matrix.mul_assoc, Matrix.mul_assoc _ P, hd]
  exact (spectral h.isHermitian).symm

end

end QuantumSwitch.InverseRoot
