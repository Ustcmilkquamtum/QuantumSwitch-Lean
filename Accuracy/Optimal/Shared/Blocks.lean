import Accuracy.Optimal.Shared.DirectionTail
import QuantumSwitch.Young.Bounds

/-! # Positive matrices with bounded diagonal compressions -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

variable {G T : Type} [DecidableEq G]

def blocks (Q : G → CMatrix T) : CMatrix (G × T) :=
  Matrix.of fun i j => if i.1 = j.1 then Q i.1 i.2 j.2 else 0

def diagBlock (Z : CMatrix (G × T)) (g : G) : CMatrix T :=
  Z.submatrix (Prod.mk g) (Prod.mk g)

variable [Fintype G] [Fintype T] [DecidableEq T]

omit [DecidableEq T] [Fintype G] [Fintype T] in
theorem blocks_adjoint (Q : G → CMatrix T) : (blocks Q)ᴴ = blocks fun i => (Q i)ᴴ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b <;> simp [blocks,h,eq_comm]

omit [DecidableEq T] in
theorem blocks_mul (Q L : G → CMatrix T) :
    blocks Q * blocks L = blocks (fun i => Q i * L i) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b <;> simp [blocks,h,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]

omit [DecidableEq T] in
theorem blocks_proj {Q : G → CMatrix T} (hq : ∀ g, IsStarProjection (Q g)) :
    IsStarProjection (blocks Q) := by
  refine ⟨?_,?_⟩
  · change blocks Q * blocks Q = _
    rw [blocks_mul]
    exact congrArg blocks (funext fun i => (hq i).isIdempotentElem.eq)
  · change (blocks Q)ᴴ = _
    rw [blocks_adjoint]
    exact congrArg blocks (funext fun i => show (Q i)ᴴ = Q i from (hq i).isSelfAdjoint)

omit [DecidableEq T] in
theorem diagBlock_compress (Q : G → CMatrix T) (Z : CMatrix (G × T)) (g : G) :
    diagBlock (blocks Q * Z * blocks Q) g = Q g * diagBlock Z g * Q g := by
  ext i j
  simp [diagBlock,blocks,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite,ite_mul]

omit [DecidableEq G] [DecidableEq T] [Fintype G] [Fintype T] in
theorem diagBlock_nonneg {Z : CMatrix (G × T)} (hz : 0 ≤ Z) (g : G) :
    0 ≤ diagBlock Z g := (hz.posSemidef.submatrix _).nonneg

omit [DecidableEq T] in
theorem realForm_gram {U : Type} [Fintype U] (A : Matrix U T ℂ) (v : T → ℂ) :
    realForm (Aᴴ * A) v = lengthSq (A *ᵥ v) := by
  have he : (lengthSq (A *ᵥ v) : ℂ) = star v ⬝ᵥ (Aᴴ * A) *ᵥ v := by
    rw [lengthSq_inner,star_mulVec,← dotProduct_mulVec,mulVec_mulVec]
  rw [realForm,← he,Complex.ofReal_re]

omit [DecidableEq G] [DecidableEq T] [Fintype G] [Fintype T] in
theorem diagBlock_gram {U : Type} [Fintype U] (A : Matrix U (G × T) ℂ) (g : G) :
    diagBlock (Aᴴ * A) g =
      (A.submatrix id (Prod.mk g))ᴴ * A.submatrix id (Prod.mk g) := by
  ext i j
  simp [diagBlock,Matrix.mul_apply]

omit [DecidableEq G] [DecidableEq T] in
theorem gram_block_estimate {U : Type} [Fintype U] (A : Matrix U (G × T) ℂ)
    (v : G × T → ℂ) :
    realForm (Aᴴ * A) v ≤
      (Fintype.card G : ℝ) * ∑ g, realForm (diagBlock (Aᴴ * A) g) (fun i => v (g,i)) := by
  simp_rw [diagBlock_gram,realForm_gram]
  unfold lengthSq
  rw [Finset.sum_comm (s := Finset.univ (α := G)),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let x (g : G) := ∑ t, A i (g,t) * v (g,t)
  have he := lengthSq_dot (fun _ : G => 1) x
  simp only [lengthSq,norm_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_one,dotProduct,one_mul] at he
  simpa only [mulVec,dotProduct,Fintype.sum_prod_type,x,submatrix_apply,id_eq] using he

theorem block_estimate {Z : CMatrix (G × T)} (hz : 0 ≤ Z)
    {b : ℝ} (hd : ∀ g, diagBlock Z g ≤ b • (1 : CMatrix T)) :
    Z ≤ ((Fintype.card G : ℝ) * b) • (1 : CMatrix (G × T)) := by
  have he : (CFC.sqrt Z)ᴴ * CFC.sqrt Z = Z := by
    rw [(CFC.sqrt_nonneg Z).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _ hz]
  apply form_le_of_unit hz.posSemidef.isHermitian
  intro v hv
  have h := gram_block_estimate (CFC.sqrt Z) v
  rw [he] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ g, b * lengthSq (fun i => v (g,i)) := by
      refine Finset.sum_le_sum fun g _ => ?_
      have hf := (Matrix.le_iff.mp (hd g)).dotProduct_mulVec_nonneg (fun i => v (g,i))
      have hh := (Complex.le_def.mp hf).1
      rw [Complex.zero_re,sub_mulVec,dotProduct_sub,Complex.sub_re,sub_nonneg] at hh
      rw [← realForm_one,← realForm_smul]
      exact hh
    _ = b := by rw [← Finset.mul_sum,← lengthSq_sum,hv,mul_one]

theorem compressed_norm {Z : CMatrix (G × T)} (hz : 0 ≤ Z)
    {Q : G → CMatrix T} (hq : ∀ g, IsStarProjection (Q g))
    {b : ℝ} (hb : 0 ≤ b) (hd : ∀ g, Q g * diagBlock Z g * Q g ≤ b • (1 : CMatrix T)) :
    ‖blocks Q * Z * blocks Q‖ ≤ (Fintype.card G : ℝ) * b := by
  have he := hz.posSemidef.conjTranspose_mul_mul_same (blocks Q)
  rw [show (blocks Q)ᴴ = blocks Q from (blocks_proj hq).isSelfAdjoint] at he
  refine Young.norm_of_pos_le he (by positivity) (block_estimate he.nonneg ?_)
  intro g
  rw [diagBlock_compress]
  exact hd g

end QuantumSwitch.Accuracy.Optimal.Shared
