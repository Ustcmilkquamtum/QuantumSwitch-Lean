import Accuracy.Cut.Axes
import Accuracy.Cut.Reference

/-!
# Coherent assignments and the negative-control outcome

The control is part of an external reference, so the same simulated
channel acts on both arms and on their off-diagonal operators.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure.Direct
open Cut Score

variable {I X Y : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def tag (P Q : Matrix X I ℂ) : Matrix X (Fin 2 × I) ℂ :=
  Matrix.of fun x i => half * if i.1 = 0 then P x i.2 else Q x i.2

omit [DecidableEq I] [DecidableEq X] in
theorem tag_mass (P Q : Matrix X I ℂ) (hp : mass P = 1) (hq : mass Q = 1) :
    mass (tag P Q) = 1 := by
  have h : tag P Q * (tag P Q)ᴴ = (2:ℂ)⁻¹ • (P * Pᴴ + Q * Qᴴ) := by
    ext x y
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, tag,
      Matrix.of_apply, Matrix.conjTranspose_apply, star_mul, half_star, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rw [← half_square]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [mass, h, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, Complex.mul_re,
    Complex.add_re]
  unfold mass at hp hq
  rw [hp, hq]
  norm_num

/-- The user swaps the returned wires in the second branch and then
measures the external control in the negative direction. -/
def minus (I : Type) [DecidableEq I] (e : Y ≃ Y) : Matrix (I × Y) ((Fin 2 × I) × Y) ℂ :=
  Matrix.of fun x y =>
    (if y = ((0,x.1),x.2) then half else 0) -
      (if y = ((1,x.1),e x.2) then half else 0)

theorem minus_apply {Z : Type} (e : Y ≃ Y)
    (M : Matrix ((Fin 2 × I) × Y) Z ℂ) (i : I) (x : Y) (z : Z) :
    (minus I e * M) (i,x) z = half * M ((0,i),x) z - half * M ((1,i), e x) z := by
  simp [minus, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem minus_iso (e : Y ≃ Y) :
    minus I e * (minus I e)ᴴ = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [minus_apply]
  by_cases hi : i = j <;> by_cases hx : x = y <;>
    simp [minus, hi, hx, Matrix.one_apply, half_star, half_square]
  norm_num

def negative (I : Type) [Fintype I] [DecidableEq I] (e : Y ≃ Y) :=
  (minus I e)ᴴ * minus I e

theorem good_negative (e : Y ≃ Y) : Good (negative I e) := by
  apply good_projection
  · simp [negative]
  · rw [negative, Matrix.mul_assoc, ← Matrix.mul_assoc (minus I e),
      minus_iso, Matrix.one_mul]

def col (P : Matrix Y I ℂ) : Matrix (I × Y) Unit ℂ :=
  Matrix.of fun p _ => P p.2 p.1

omit [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] in
theorem col_pure (P : Matrix Y I ℂ) : pure P = col P * (col P)ᴴ := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Cut.pure, col, Matrix.mul_apply]

omit [DecidableEq X] in
theorem minus_col (e : Y ≃ Y) (K : Matrix Y X ℂ) (P Q : Matrix X I ℂ) :
    minus I e * col (K * tag P Q) =
      (2:ℂ)⁻¹ • col (K * P - (K * Q).submatrix e id) := by
  ext ⟨i,x⟩ z
  rw [minus_apply, ← half_square]
  simp [col, Matrix.submatrix_apply, tag, Matrix.mul_apply, Matrix.smul_apply,
    Finset.mul_sum, mul_sub]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq X] in
theorem timing_probability (e : Y ≃ Y) (K : Matrix Y X ℂ) (P Q : Matrix X I ℂ) :
    (negative I e * pure (K * tag P Q)).trace =
      (4:ℂ)⁻¹ * (pure (K * P - (K * Q).submatrix e id)).trace := by
  let M := col (K * tag P Q)
  have ht : (negative I e * (M * Mᴴ)).trace =
      ((minus I e * M) * (minus I e * M)ᴴ).trace := by
    rw [negative, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [col_pure, ht]
  unfold M
  rw [minus_col, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, col_pure,
    Matrix.trace_smul, Matrix.trace_smul]
  simp only [smul_eq_mul, star_inv₀, star_ofNat]
  ring

end QuantumSwitch.Accuracy.Erasure.Direct
