import Accuracy.Allocation.Physical.Selected
import Accuracy.Cut.Effect
import QuantumSwitch.Circuits.Multilinear

/-! # A positive test of a marked B call, with an arbitrary reference -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical


variable {X Y R U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype R] [DecidableEq R] [Fintype U]

def col (P : Matrix X R ℂ) : Matrix (R × X) Unit ℂ := Matrix.of fun z _ => P z.2 z.1

def value (P : Matrix X R ℂ) (B : Matrix Y (R × X) ℂ) (A : MatrixMap X X) :=
  ((Bᴴ * B) * Cut.reference A P).trace.re

omit [DecidableEq X] [DecidableEq Y] [DecidableEq R] in
theorem square (P : Matrix X R ℂ) (B : Matrix Y (R × X) ℂ) :
    ((Bᴴ * B) * Cut.pure P).trace.re = mass (B * col P) := by
  have hv : Cut.pure P = col P * (col P)ᴴ := by
    ext; simp [col,Cut.pure,Matrix.mul_apply]
  rw [hv,mass,conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Bᴴ]
  simp only [Matrix.mul_assoc]

omit [DecidableEq Y] in
theorem value_kraus (P : Matrix X R ℂ) (B : Matrix Y (R × X) ℂ) (K : U → CMatrix X) :
    value P B (MatrixMap.ofKraus K) = ∑ l, mass (B * col (K l * P)) := by
  rw [value,Cut.reference_kraus,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  exact sum_congr rfl fun _ _ => square _ _

omit [DecidableEq Y] in
theorem dominated (P : Matrix X R ℂ) (B : Matrix Y (R × X) ℂ)
    {A D : MatrixMap X X} {a : ℝ} (h : MatrixMap.IsCompletelyPositive ((a:ℂ) • D - A)) :
    value P B A ≤ a * value P B D := by
  have h₁ := Cut.reference_nonneg h P
  have he : Cut.reference ((a:ℂ) • D - A) P = (a:ℂ) • Cut.reference D P - Cut.reference A P := by
    have hx : (a:ℂ) • D - A = -A + (a:ℂ) • D := sub_eq_neg_add _ _
    ext i j
    simp only [Cut.reference,hx,Circuit.kron_add_smul_left,LinearMap.add_apply,
      LinearMap.smul_apply,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply]
    have hg := MatrixMap.kron_sub_left (0 : MatrixMap X X) A (Channel.idChannel R).map
    have hz : MatrixMap.kron (0 : MatrixMap X X) (Channel.idChannel R).map = 0 := by
      apply MatrixMap.choi_inj
      ext ⟨⟨x,i⟩,u⟩ ⟨⟨y,j⟩,v⟩
      simp only [MatrixMap.choi, single_prod_eq_kronecker_single, MatrixMap.kron_apply_kronecker]
      simp
    rw [hz,zero_sub,zero_sub] at hg
    rw [hg,LinearMap.neg_apply,Matrix.neg_apply,sub_eq_neg_add]
  rw [he,sub_nonneg] at h₁
  have h₂ := pair_mono h₁ (posSemidef_conjTranspose_mul_self B).nonneg
  rw [Matrix.trace_mul_comm,Matrix.smul_mul,Matrix.trace_smul,
    Matrix.trace_mul_comm (Cut.reference D P),smul_eq_mul,Complex.re_ofReal_mul] at h₂
  exact h₂

omit [DecidableEq Y] in
theorem test_close {A D : Channel X X} {ε : ℝ} (h : CompleteBound A D ε)
    (P : Matrix X R ℂ) (hp : mass P = 1) (B : Matrix Y (R × X) ℂ) (hb : ‖B‖ ≤ 1) :
    value P B A.map ≤ value P B D.map + ε := by
  have he : Cut.Good (Bᴴ * B) := ⟨(posSemidef_conjTranspose_mul_self B).nonneg,
    (TwoSided.opNorm_le_one_iff_gram_le_one B).mp hb⟩
  have hh := (abs_le.mp (Cut.effect_error he
    ((Cut.reference_tp A P).trans (Cut.reference_tp D P).symm) (Cut.reference_close h P hp))).2
  exact sub_le_iff_le_add'.mp hh

end QuantumSwitch.Accuracy.Allocation.Test
