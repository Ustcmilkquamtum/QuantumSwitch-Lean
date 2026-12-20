import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-dimensional probes for the fixed-process lemma

This is the finite-dimensional algebra used in Supplement S2.C. In place of
holomorphic continuation we use a quaternion basis and pairwise sums of its
elements. Each probe is proportional to a genuine unitary. The finite
identities below apply to the amplitudes. No continuation of a Choi
positivity identity to nonunitary channels is assumed.
-/

noncomputable section
namespace QuantumSwitch.Paper.Exact

open Complex
open scoped Matrix ComplexConjugate

abbrev Bit := Fin 2
abbrev Q := Matrix Bit Bit ℂ
abbrev P := Matrix (Bit × Bit) (Bit × Bit) ℂ

/-- The three traceless quaternion units. The remaining generator is the identity. -/
def axis (i : Fin 3) : Q :=
  ![!![0, 1; -1, 0], !![0, I; I, 0], !![I, 0; 0, -I]] i

def scalar : Q →ₗ[ℂ] ℂ where
  toFun X := (X 0 0 + X 1 1) / 2
  map_add' _ _ := by simp only [Matrix.add_apply]; ring
  map_smul' _ _ := by simp only [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- Coordinates of the traceless part in the quaternion basis. -/
def coord (i : Fin 3) : Q →ₗ[ℂ] ℂ where
  toFun X := ![(X 0 1 - X 1 0) / 2, -(X 0 1 + X 1 0) * I / 2,
               -(X 0 0 - X 1 1) * I / 2] i
  map_add' _ _ := by fin_cases i <;> simp [Matrix.add_apply] <;> ring
  map_smul' _ _ := by fin_cases i <;> simp [Matrix.smul_apply] <;> ring

@[simp]
theorem scalar_one : scalar 1 = 1 := by
  norm_num [scalar, Matrix.one_apply]

@[simp]
theorem scalar_axis (i : Fin 3) : scalar (axis i) = 0 := by
  fin_cases i <;> norm_num [scalar, axis]

@[simp]
theorem coord_one (i : Fin 3) : coord i 1 = 0 := by
  fin_cases i <;> norm_num [coord, Matrix.one_apply]

@[simp]
theorem coord_axis (i j : Fin 3) : coord i (axis j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [coord, axis, Complex.I_mul_I] <;>
    linear_combination -Complex.I_sq

theorem axis_expand (X : Q) :
    X = scalar X • (1 : Q) + coord 0 X • axis 0 + coord 1 X • axis 1 +
      coord 2 X • axis 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalar, coord, axis] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem axis_ext {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {f g : Q →ₗ[ℂ] V} (h1 : f 1 = g 1) (h : ∀ i, f (axis i) = g (axis i)) :
    f = g := by
  apply LinearMap.ext
  intro X
  rw [axis_expand X]
  simp only [map_add, map_smul, h, h1]

theorem eq_scalar {X : Q} (h : ∀ i, coord i X = 0) : X = scalar X • (1 : Q) := by
  simpa only [h, zero_smul, add_zero] using axis_expand X

theorem eq_of_coords {X Y : Q} (h₀ : scalar X = scalar Y)
    (h : ∀ i, coord i X = coord i Y) : X = Y := by
  have E := axis_expand X
  simp only [h₀, h] at E
  exact E.trans (axis_expand Y).symm

/-- Extend prescribed scalar values on the quaternion basis linearly. -/
def qForm (a : ℂ) (b : Fin 3 → ℂ) : Q →ₗ[ℂ] ℂ :=
  a • scalar + b 0 • coord 0 + b 1 • coord 1 + b 2 • coord 2

@[simp]
theorem qForm_one (a : ℂ) (b : Fin 3 → ℂ) : qForm a b 1 = a := by
  simp [qForm]

@[simp]
theorem qForm_axis (a : ℂ) (b : Fin 3 → ℂ) (i : Fin 3) : qForm a b (axis i) = b i := by
  fin_cases i <;> simp [qForm]

def Probe (X : Q) : Prop := ∃ (z : ℂ) (U : Q), Uᴴ * U = 1 ∧ X = z • U

theorem probe_one : Probe 1 := ⟨1, 1, by simp, by simp⟩

theorem axis_skew (i : Fin 3) : (axis i)ᴴ = -axis i := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [axis, Complex.star_def]

theorem axis_sq (i : Fin 3) : axis i * axis i = -1 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [axis, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I, Matrix.one_apply]

theorem axis_unitary (i : Fin 3) : (axis i)ᴴ * axis i = 1 := by
  rw [axis_skew, neg_mul, axis_sq, neg_neg]

theorem probe_axis (i : Fin 3) : Probe (axis i) := ⟨1, axis i, axis_unitary i, by simp⟩

theorem axis_anticomm {i j : Fin 3} (h : i ≠ j) : axis i * axis j = -(axis j * axis i) := by
  ext a b
  fin_cases i <;> fin_cases j <;> first | contradiction | skip
  all_goals fin_cases a <;> fin_cases b <;>
    norm_num [axis, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

private theorem probe_of_twice {X : Q} (h : Xᴴ * X = (2 : ℂ) • (1 : Q)) : Probe X := by
  let c := ((1 : ℂ) + I) / 2
  have hc : star c * c * 2 = 1 := by
    simp [c, Complex.star_def]
    linear_combination -Complex.I_sq / 2
  refine ⟨star c * 2, c • X, ?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, h, smul_smul, smul_smul,
      mul_assoc, ← mul_assoc, hc, one_smul]
  · rw [smul_smul, mul_right_comm, hc, one_smul]

theorem probe_axis_add {i j : Fin 3} (h : i ≠ j) : Probe (axis i + axis j) := by
  apply probe_of_twice
  rw [Matrix.conjTranspose_add, add_mul, mul_add, mul_add, axis_unitary, axis_unitary,
    axis_skew, axis_skew, neg_mul, neg_mul, axis_anticomm h, neg_neg, two_smul]
  simp [add_comm, add_left_comm, add_assoc]

theorem probe_one_add (i : Fin 3) : Probe (1 + axis i) := by
  apply probe_of_twice
  rw [Matrix.conjTranspose_add, add_mul, mul_add, mul_add, axis_unitary, axis_skew,
    Matrix.conjTranspose_one, one_mul, one_mul, mul_one, two_smul]
  simp [add_comm, add_left_comm, add_assoc]

def bracket (X Y : Q) := X * Y - Y * X

@[simp] theorem bracket_self (X : Q) : bracket X X = 0 := by simp [bracket]
@[simp] theorem bracket_one (X : Q) : bracket X 1 = 0 := by simp [bracket]
@[simp] theorem one_bracket (X : Q) : bracket 1 X = 0 := by simp [bracket]

theorem bracket_flip (X Y : Q) : bracket Y X = -bracket X Y := by
  exact (neg_sub _ _).symm

theorem bracket_add_left (X Y Z : Q) : bracket (X + Y) Z = bracket X Z + bracket Y Z := by
  simp only [bracket, add_mul, mul_add, add_sub_add_comm]

theorem bracket_add_right (X Y Z : Q) : bracket X (Y + Z) = bracket X Y + bracket X Z := by
  simp only [bracket, add_mul, mul_add, add_sub_add_comm]

theorem coord_bracket_left (i j : Fin 3) : coord i (bracket (axis i) (axis j)) = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [coord, axis, bracket, Matrix.mul_apply,
    Fin.sum_univ_two, Complex.I_mul_I]

theorem coord_bracket_right (i j : Fin 3) : coord j (bracket (axis i) (axis j)) = 0 := by
  rw [bracket_flip, map_neg, coord_bracket_left, neg_zero]

theorem coord_bracket_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    coord k (bracket (axis i) (axis j)) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | skip
  all_goals norm_num [coord, axis, bracket, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]

theorem exists_third {i j : Fin 3} (h : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

theorem bracket_axis_ne {i j : Fin 3} (h : i ≠ j) : bracket (axis i) (axis j) ≠ 0 := by
  obtain ⟨k, hi, hj⟩ := exists_third h
  intro heq
  exact coord_bracket_ne h hi hj (by rw [heq, map_zero])

end QuantumSwitch.Paper.Exact
