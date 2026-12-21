import Accuracy.Optimal.Shared.Calibration.SpinMoment

/-!
# Averaging diagonal velocities over involutive permutations

On a cyclically indexed basis the permutations i ↦ j−i are reflections.
The difference from each reflected diagonal interchanges the two
eigenspaces of the reflection.
-/

open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]

def reflect (j i : T) := (Fintype.equivFin T).symm (Fintype.equivFin T j - Fintype.equivFin T i)

omit [DecidableEq T] in
theorem reflect_twice (j i : T) : reflect j (reflect j i) = i := by
  have : NeZero (Fintype.card T) := ⟨Fintype.card_pos.ne'⟩
  simp [reflect,sub_sub_cancel]

omit [DecidableEq T] in
theorem reflect_sum (f : T → ℂ) (i : T) : ∑ j, f (reflect j i) = ∑ j, f j := by
  have : NeZero (Fintype.card T) := ⟨Fintype.card_pos.ne'⟩
  let e : T ≃ T := {
    toFun j := reflect j i
    invFun j := (Fintype.equivFin T).symm (Fintype.equivFin T j + Fintype.equivFin T i)
    left_inv j := by simp [reflect]
    right_inv j := by simp [reflect] }
  exact e.sum_comp f

def rev (j : T) : CMatrix T := Matrix.of fun x y => if reflect j x = y then 1 else 0

theorem rev_adjoint (j : T) : (rev j)ᴴ = rev j := by
  ext x y
  have h : reflect j y = x ↔ reflect j x = y :=
    ⟨fun he => by rw [← he,reflect_twice],fun he => by rw [← he,reflect_twice]⟩
  simp [rev,h]

theorem rev_square (j : T) : rev j * rev j = 1 := by
  ext x y
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (reflect j x) (Finset.mem_univ _)]
  · simp [rev,Matrix.one_apply,reflect_twice]
  · intro t _ ht
    simp [rev,Ne.symm ht]

def antisym (f : T → ℂ) (j : T) : CMatrix T :=
  Matrix.diagonal fun i => f i - f (reflect j i)

theorem rev_antisym (f : T → ℂ) (j : T) :
    rev j * antisym f j = -(antisym f j * rev j) := by
  ext x y
  rw [antisym,Matrix.mul_diagonal,Matrix.neg_apply,Matrix.diagonal_mul]
  by_cases h : reflect j x = y
  · simp [rev,← h,reflect_twice]
  · simp [rev,h]

def plus (j : T) : CMatrix T := (1/2:ℝ) • (1 + rev j)

theorem plus_proj (j : T) : IsStarProjection (plus j) := by
  constructor
  · change plus j * plus j = plus j
    have he : (1+rev j) * (1+rev j) = (2:ℝ) • (1+rev j) := by
      rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,rev_square,
        two_smul]
      abel
    rw [plus,Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,smul_smul]
    norm_num
  · change (plus j)ᴴ = plus j
    rw [plus,conjTranspose_smul,star_trivial,conjTranspose_add,conjTranspose_one,rev_adjoint]

theorem plus_exchange (f : T → ℂ) (j : T) : Exchanges (plus j) (antisym f j) := by
  have he : plus j * antisym f j = antisym f j * (1-plus j) := by
    rw [plus,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,rev_antisym,
      Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,
      smul_add,smul_neg,smul_add]
    module
  refine ⟨plus_proj _,?_,?_⟩
  · rw [he,Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,(plus_proj j).isIdempotentElem.eq,
      sub_self,Matrix.mul_zero]
  · rw [Matrix.sub_mul,Matrix.one_mul,he,Matrix.mul_sub (antisym f j) 1,Matrix.mul_one,
      sub_sub_cancel,Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,
      (plus_proj j).isIdempotentElem.eq,sub_self,Matrix.mul_zero]

omit [Nonempty T] in
theorem antisym_norm (f : T → ℂ) (hf : ∀ i, ‖f i‖ ≤ 8) (j : T) : ‖antisym f j‖ ≤ 16 := by
  rw [antisym,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 16)).mpr fun i =>
    (norm_sub_le _ _).trans (by linarith [hf i,hf (reflect j i)])

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
