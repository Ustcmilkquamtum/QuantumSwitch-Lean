import QuantumSwitch.Stinespring.Port.Rotation

/-!
# Partial transpose converts the pair symmetry to a two-copy symmetry

This step allows the ordinary two-copy Schur–Weyl theorem to be used
for the conjugate-by-standard representation. No positivity is assumed
for the partial transpose.
-/

namespace QuantumSwitch.Port

open QIT Matrix
open scoped Kronecker

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T]

def pt (D : CMatrix (T × T)) : CMatrix (T × T) :=
  Matrix.of fun p q => D (q.1,p.2) (p.1,q.2)

omit [Fintype T] [DecidableEq T] in
theorem pt_involution (D : CMatrix (T × T)) : pt (pt D) = D := rfl

theorem pt_mul_left (D : CMatrix (T × T)) (A : CMatrix T) :
    pt ((A ⊗ₖ (1 : CMatrix T)) * D) = pt D * (Aᵀ ⊗ₖ (1 : CMatrix T)) := by
  ext ⟨x,u⟩ ⟨y,v⟩
  simp [pt, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, mul_comm]

theorem pt_mul_right (D : CMatrix (T × T)) (A : CMatrix T) :
    pt (((1 : CMatrix T) ⊗ₖ A) * D) = ((1 : CMatrix T) ⊗ₖ A) * pt D := by
  ext ⟨x,u⟩ ⟨y,v⟩
  simp [pt, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

theorem pt_left_mul (D : CMatrix (T × T)) (A : CMatrix T) :
    pt (D * (A ⊗ₖ (1 : CMatrix T))) = (Aᵀ ⊗ₖ (1 : CMatrix T)) * pt D := by
  ext ⟨x,u⟩ ⟨y,v⟩
  simp [pt, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, mul_comm]

theorem pt_right_mul (D : CMatrix (T × T)) (A : CMatrix T) :
    pt (D * ((1 : CMatrix T) ⊗ₖ A)) = pt D * ((1 : CMatrix T) ⊗ₖ A) := by
  ext ⟨x,u⟩ ⟨y,v⟩
  simp [pt, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite]

theorem pt_commute (D : CMatrix (T × T)) (U : Rotation T)
    (h : Commute D (pairAction U)) : Commute (pt D) (U.val ⊗ₖ U.val) := by
  have hu : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hu' : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hb : bar U * U.valᵀ = 1 := by
    rw [bar, ← Matrix.transpose_mul, hu', Matrix.transpose_one]
  have he : D * ((1 : CMatrix T) ⊗ₖ U.val) =
      (((1 : CMatrix T) ⊗ₖ U.val) * ((bar U ⊗ₖ (1 : CMatrix T)) * D)) *
        (U.valᵀ ⊗ₖ (1 : CMatrix T)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      show ((bar U ⊗ₖ U.val) * D) = D * (bar U ⊗ₖ U.val) from h.eq.symm,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hb, Matrix.mul_one]
  have hpt := congrArg pt he
  rw [pt_right_mul, pt_left_mul, pt_mul_right, pt_mul_left, Matrix.transpose_transpose,
    bar, Matrix.transpose_transpose, ← Matrix.mul_assoc _ (pt D) _,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (pt D), ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul] at hpt
  have ht := congrArg (fun X => X * (U.val ⊗ₖ (1 : CMatrix T))) hpt
  simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hu, Matrix.mul_one,
    Matrix.one_mul, Matrix.one_kronecker_one] at ht
  exact ht

end

end QuantumSwitch.Port
