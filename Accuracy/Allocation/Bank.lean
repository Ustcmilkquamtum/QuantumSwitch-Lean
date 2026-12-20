import Accuracy.Allocation.Gram

/-! # Simultaneous factorization of the two color tests -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {m : ℕ}
  {Z : CMatrix (Pair I)}

def bank (Z : CMatrix (Pair I)) (c : Color) (s : Finset (Fin m)) :
    Matrix (Fin m × Record I m) (Record I m) ℂ := Matrix.of fun p q =>
  if p.1 ∈ s then (cup I 0 c p.1 * undo Z p.1) p.2 q else 0

theorem bank_mul (Z : CMatrix (Pair I)) (c d : Color) (s : Finset (Fin m)) :
    (bank Z c s)ᴴ * bank Z d s = over Z c d s := by
  have he (i : Fin m) :
      (cup I 0 c i * undo Z i)ᴴ * (cup I 0 d i * undo Z i) = component Z c d i := by
    rw [component_eq,Matrix.conjTranspose_mul,undo_adjoint,cup_adjoint,
      Matrix.mul_assoc,← Matrix.mul_assoc (cup I c 0 i),cup_mul,Matrix.mul_assoc]
  ext p q
  rw [over,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [bank,Matrix.of_apply,Matrix.conjTranspose_apply,apply_ite,star_zero,
    ite_mul,zero_mul,mul_zero,← Finset.ite_sum_zero,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.inter_self]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← he]
  rfl

theorem bank_bound (hz : ‖Z‖ ≤ 1/2) (c : Color) (s : Finset (Fin m)) :
    ‖bank Z c s‖^2 ≤ 2 * (1 + m / dim I) := by
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self,bank_mul]
  exact gram_bound hz c s

theorem over_bound (hz : ‖Z‖ ≤ 1/2) (c d : Color) (s : Finset (Fin m)) :
    ‖over Z c d s‖ ≤ 2 * (1 + m / dim I) := by
  rw [← bank_mul]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  nlinarith [bank_bound hz c s,bank_bound hz d s,
    sq_nonneg (‖bank Z c s‖ - ‖bank Z d s‖)]

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def pair (M : CMatrix A) (X Y : Matrix A B ℂ) := (M * Y * Xᴴ).trace.re

def expect (M : CMatrix A) (X : Matrix A B ℂ) := pair M X X

theorem expect_gram (U : Matrix C A ℂ) (X : Matrix A B ℂ) :
    expect (Uᴴ * U) X = mass (U * X) := by
  rw [expect,pair,mass,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.trace_mul_cycle (U*X) Xᴴ Uᴴ]
  simp only [Matrix.mul_assoc]

theorem pair_gram (U V : Matrix C A ℂ) (X Y : Matrix A B ℂ) :
    2 * pair (Uᴴ * V) X Y ≤ expect (Uᴴ * U) X + expect (Vᴴ * V) Y := by
  have hh := mass_nonneg (V * Y - U * X)
  let R := V * Y * (U * X)ᴴ
  have ht : (U * X * (V * Y)ᴴ).trace.re = R.trace.re := by
    have he : U * X * (V * Y)ᴴ = Rᴴ := by simp [R,Matrix.conjTranspose_mul]
    rw [he,Matrix.trace_conjTranspose]
    simp
  have he : pair (Uᴴ * V) X Y = R.trace.re := by
    rw [pair,show R = V * Y * (U * X)ᴴ from rfl,Matrix.conjTranspose_mul,
      ← Matrix.mul_assoc,Matrix.trace_mul_cycle (V*Y) Xᴴ Uᴴ]
    simp only [Matrix.mul_assoc]
  rw [mass,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,Complex.sub_re,Complex.sub_re,
    Complex.sub_re,ht] at hh
  rw [expect_gram,expect_gram,he]
  unfold mass
  unfold R at *
  linarith

theorem colors_pair (Z : CMatrix (Pair I)) (s : Finset (Fin m))
    (X Y : Matrix (Record I m) B ℂ) :
    2 * pair (over Z 0 1 s) X Y ≤
      expect (over Z 0 0 s) X + expect (over Z 1 1 s) Y := by
  rw [← bank_mul,← bank_mul,← bank_mul]
  exact pair_gram _ _ _ _

end QuantumSwitch.Accuracy.Allocation
