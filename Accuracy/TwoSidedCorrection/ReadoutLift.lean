import Accuracy.TwoSidedCorrection.PortReadout

/-!
# Spectators for the sender readout

The receiver and program registers are kept in the output. This makes
the use of a genuine sender isometry in (113) explicit.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Auxiliary Tracial
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {ι α σ r τ : Type} [Fintype ι] [Fintype α] [Fintype σ] [Fintype r] [Fintype τ]
  [DecidableEq ι] [DecidableEq α] [DecidableEq σ] [DecidableEq r] [DecidableEq τ]

def splitSender (ι α σ r : Type) : ((ι × α × σ) × r) ≃ (((ι × σ) × r) × α) where
  toFun x := (((x.1.1,x.1.2.2),x.2),x.1.2.1)
  invFun x := ((x.1.1.1,x.2,x.1.1.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def liftRead (α r : Type) [DecidableEq α] [DecidableEq r] (F : Matrix τ (ι × σ) ℂ) :=
  ((F ⊗ₖ (1 : Matrix r r ℂ)) ⊗ₖ (1 : Matrix α α ℂ)).submatrix id (splitSender ι α σ r)

omit [Fintype ι] [Fintype σ] [DecidableEq τ] in
theorem liftRead_iso {F : Matrix τ (ι × σ) ℂ} (hf : Fᴴ * F = 1) :
    (liftRead α r F)ᴴ * liftRead α r F = 1 := by
  rw [liftRead, conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hf, Matrix.one_mul, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

omit [Fintype ι] [Fintype α] [Fintype σ] [Fintype r] [Fintype τ]
    [DecidableEq ι] [DecidableEq σ] [DecidableEq τ] in
theorem liftRead_entry (F : Matrix τ (ι × σ) ℂ) (a : τ) (u : r) (b : α) (i : ι)
    (c : α) (s : σ) (v : r) :
    liftRead α r F ((a,u),b) ((i,c,s),v) =
      F a (i,s) * (1 : Matrix r r ℂ) u v * (1 : Matrix α α ℂ) b c := rfl

omit [Fintype ι] [Fintype α] [Fintype σ] [Fintype r] [DecidableEq σ] [DecidableEq r] in
theorem reorder_append (χ : Matrix σ r ℂ) :
    append (ι := ι) (α := α) χ =
      (Program.embed ι χ ⊗ₖ (1 : Matrix α α ℂ)).submatrix (splitSender ι α σ r) id := by
  ext ⟨⟨i,a,s⟩,x⟩ ⟨j,b⟩
  by_cases h : i = j <;> by_cases k : a = b <;>
    simp [append, Program.embed, splitSender, h, k]

omit [Fintype ι] [Fintype α] [Fintype σ] [Fintype r] [DecidableEq ι] [DecidableEq σ] in
theorem reorder_H (H : Matrix (ι × σ) (ι × σ) ℂ) :
    correction α r (block H) =
      ((H ⊗ₖ (1 : Matrix r r ℂ)) ⊗ₖ (1 : Matrix α α ℂ)).submatrix
        (splitSender ι α σ r) (splitSender ι α σ r) := by
  ext ⟨⟨i,a,s⟩,x⟩ ⟨⟨j,b,t⟩,y⟩
  change (1 : Matrix α α ℂ) a b * H (i,s) (j,t) * (1 : Matrix r r ℂ) x y =
    H (i,s) (j,t) * (1 : Matrix r r ℂ) x y * (1 : Matrix α α ℂ) a b
  ring

omit [Fintype τ] [DecidableEq τ] in
theorem liftRead_effect (F : Matrix τ (ι × σ) ℂ) (H : Matrix (ι × σ) (ι × σ) ℂ)
    (χ : Matrix σ r ℂ) :
    liftRead α r F * (1 + correction α r (block H)) * append χ =
      applyTo χ (F * (1 + H)) ⊗ₖ (1 : Matrix α α ℂ) := by
  have h : 1 + correction α r (block H) =
      (((1 + H) ⊗ₖ (1 : Matrix r r ℂ)) ⊗ₖ (1 : Matrix α α ℂ)).submatrix
        (splitSender ι α σ r) (splitSender ι α σ r) := by
    rw [Matrix.add_kronecker, Matrix.add_kronecker, Matrix.one_kronecker_one,
      Matrix.one_kronecker_one, Matrix.submatrix_add, Pi.add_apply, Pi.add_apply,
      Matrix.submatrix_one_equiv, reorder_H]
  rw [h, liftRead, reorder_append, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, Matrix.submatrix_id_id]
  rfl

theorem liftRead_compare (χ : Matrix σ r ℂ) (H : Matrix (ι × σ) (ι × σ) ℂ)
    {F : Matrix τ (ι × σ) ℂ} (hf : Fᴴ * F = 1) (Z : Matrix (τ × r) ι ℂ) :
    ‖(Z ⊗ₖ (1 : Matrix α α ℂ))ᴴ * liftRead α r F -
      (append χ)ᴴ * (1 + correction α r (block H))ᴴ‖ ≤ ‖applyTo χ (F * (1+H)) - Z‖ := by
  let A := applyTo χ (F * (1+H))
  let P := liftRead α r F
  let I := (1 : Matrix α α ℂ)
  have he : (A ⊗ₖ I)ᴴ * P = (append χ)ᴴ * (1 + correction α r (block H))ᴴ := by
    unfold A I P
    rw [← liftRead_effect, conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, liftRead_iso hf, Matrix.mul_one]
  have hs : (Z - A) ⊗ₖ I = Z ⊗ₖ I - A ⊗ₖ I := by ext i j; simp [sub_mul]
  rw [← he, ← Matrix.sub_mul, ← conjTranspose_sub, ← hs]
  refine (right_contraction (opNorm_le_one_of_isometry (liftRead_iso hf)) _).trans ?_
  rw [l2_opNorm_conjTranspose, norm_sub_rev (applyTo χ (F * (1 + H))) Z]
  exact tensor_right_norm (Z - A)

end

end QuantumSwitch.Accuracy.TwoSided.Ports
