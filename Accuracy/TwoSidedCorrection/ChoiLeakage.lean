import Accuracy.TwoSidedCorrection.BellProgram

/-!
# Weight of a rejected subspace of the input halves

The input halves of the Choi states have joint density I/dⁿ, even in a
fixed purification of every output. This converts the operator norm in
(100) into an ordinary trace of the rejected projection.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Finset Auxiliary
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ} {α β σ : Type} [Fintype α] [Fintype β] [Fintype σ]
  [DecidableEq α] [DecidableEq β] [DecidableEq σ]

def paired (n : ℕ) (α β σ : Type) :
    ((α × σ) × (Fin n → α × β)) ≃ (((α × σ) × Words n α) × Words n β) where
  toFun p := ((p.1, fun j => (p.2 j).1), fun j => (p.2 j).2)
  invFun p := (p.1.1, fun j => (p.1.2 j, p.2 j))
  left_inv _ := rfl
  right_inv _ := rfl

def liftCut (β σ : Type) [DecidableEq β] [DecidableEq σ]
    (M : Matrix (Words n α) (Words n α) ℂ) :=
  let e := separate n α β σ
  (((1 : Matrix α α ℂ) ⊗ₖ M) ⊗ₖ
    (1 : Matrix (σ × Words n β) (σ × Words n β) ℂ)).submatrix e e

omit [Fintype α] [Fintype β] [Fintype σ] in
theorem liftCut_paired (M : Matrix (Words n α) (Words n α) ℂ) :
    let e := paired n α β σ
    liftCut β σ M =
      (((1 : Matrix (α × σ) (α × σ) ℂ) ⊗ₖ M) ⊗ₖ
         (1 : Matrix (Words n β) (Words n β) ℂ)).submatrix e e := by
  intro e
  ext ⟨⟨x,s⟩,u⟩ ⟨⟨y,t⟩,v⟩
  by_cases hx : x = y <;> by_cases hs : s = t <;>
    simp [liftCut, separate, e, paired, Matrix.one_apply, hx, hs]

omit [Fintype α] [Fintype β] [Fintype σ] in
theorem liftCut_adj (M : Matrix (Words n α) (Words n α) ℂ) :
    (liftCut β σ M)ᴴ = liftCut β σ Mᴴ := by
  simp only [liftCut, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

theorem liftCut_mul (M N : Matrix (Words n α) (Words n α) ℂ) :
    liftCut β σ M * liftCut β σ N = liftCut β σ (M * N) := by
  simp only [liftCut, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype α] [Fintype β] [Fintype σ] in
theorem liftCut_compl (M : Matrix (Words n α) (Words n α) ℂ) :
    1 - liftCut β σ M = liftCut β σ (1 - M) := by
  have h : liftCut β σ (1 : Matrix (Words n α) (Words n α) ℂ) = 1 := by
    simp only [liftCut, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [← h]
  ext x y
  simp only [liftCut, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.sub_apply]
  ring

omit [DecidableEq β] [Fintype β] [Fintype σ] in
theorem paired_choi (V : Matrix β α ℂ) :
    let e := paired n α β σ
    choi (Fin n) σ V = (embed (α × σ) (copies (Fin n) (purified V))ᵀ).submatrix e id :=
  rfl

omit [DecidableEq β] in
theorem copies_gram (V : Matrix β α ℂ) (hv : Vᴴ * V = 1) :
    (copies (Fin n) (purified V))ᴴ * copies (Fin n) (purified V) =
      ((Fintype.card α : ℂ) ^ n)⁻¹ • (1 : Matrix (Words n α) (Words n α) ℂ) := by
  have hs : (Real.sqrt (Fintype.card α) : ℂ) ^ 2 = (Fintype.card α : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
  have hm : (purified V)ᴴ * purified V = (Fintype.card α : ℂ)⁻¹ • (1 : Matrix α α ℂ) := by
    simp only [purified, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_inv₀, Complex.star_def, Complex.conj_ofReal, ← pow_two, inv_pow, hs, hv]
  rw [copies_adjoint, copies_mul, hm]
  change Words.tensor (fun _ : Fin n => (Fintype.card α : ℂ)⁻¹ • (1 : Matrix α α ℂ)) = _
  rw [Words.tensor_smul (fun _ => (Fintype.card α : ℂ)⁻¹) (fun _ => 1), Words.tensor_one]
  simp

omit [DecidableEq α] in
theorem embed_input (M : Matrix α α ℂ) (R : Matrix β α ℂ) :
    let J := embed σ Rᵀ
    Jᴴ * (((1 : Matrix σ σ ℂ) ⊗ₖ M) ⊗ₖ (1 : Matrix β β ℂ)) * J =
      (M * (Rᴴ * R)ᵀ).trace • (1 : Matrix σ σ ℂ) := by
  intro J
  rw [Matrix.mul_assoc]
  ext i j
  by_cases h : i = j
  · subst j
    simp [J, embed, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
      apply_ite (starRingEnd ℂ), ite_mul, mul_ite, sum_ite_irrel, Matrix.trace, Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  · simp [J, embed, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, h, Ne.symm h,
      apply_ite (starRingEnd ℂ), ite_mul, mul_ite, sum_ite_irrel]

theorem input_expectation (V : Matrix β α ℂ) (hv : Vᴴ * V = 1)
    (M : Matrix (Words n α) (Words n α) ℂ) :
    (choi (Fin n) σ V)ᴴ * liftCut β σ M * choi (Fin n) σ V =
      (((Fintype.card α : ℂ) ^ n)⁻¹ * M.trace) • (1 : Matrix (α × σ) (α × σ) ℂ) := by
  rw [liftCut_paired, paired_choi, conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, embed_input, copies_gram V hv,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul]

theorem rejected_weight (V : Matrix β α ℂ) (hv : Vᴴ * V = 1)
    (M : Matrix (Words n α) (Words n α) ℂ) (hm : Mᴴ = M) (hM : M * M = M) :
    ‖(1 - liftCut β σ M) * choi (Fin n) σ V‖ ^ 2 ≤
      ‖(1 - M).trace‖ / (Fintype.card α : ℝ) ^ n := by
  have hq : (1 - M)ᴴ * (1 - M) = 1 - M := by
    rw [conjTranspose_sub, conjTranspose_one, hm, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hM, sub_self, sub_zero]
  rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, liftCut_compl, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (liftCut β σ (1 - M))ᴴ, liftCut_adj,
    liftCut_mul, hq, ← Matrix.mul_assoc, input_expectation V hv, norm_smul,
    Complex.norm_mul, norm_inv, norm_pow, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_of_le_one_right (by positivity) (opNorm_one_le _)

end

end QuantumSwitch.Accuracy.TwoSided.Program
