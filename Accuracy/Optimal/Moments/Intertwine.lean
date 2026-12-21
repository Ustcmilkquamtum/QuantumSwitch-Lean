import Accuracy.Optimal.Moments.Lie

/-! # Passing generators through rectangular compressions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Shared
open scoped Kronecker

variable {X Y T S : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem Flow.intertwine {F : ℂ → CMatrix X} {G : ℂ → CMatrix Y}
    {A : CMatrix X} {B : CMatrix Y} (h : Flow F A) (g : Flow G B)
    (L : Matrix Y X ℂ) (hl : ∀ t, L * F t = G t * L) : L * A = B * L := by
  ext i j
  have h₁ (i j) : HasDerivAt (fun t => (L * F t) i j) ((L * A) i j) 0 := by
    simp only [Matrix.mul_apply]
    refine HasDerivAt.fun_sum fun a _ => ?_
    simpa only [h.zero,Matrix.mul_one] using (h.deriv 0 a j).const_mul (L i a)
  have h₂ (i j) : HasDerivAt (fun t => (G t * L) i j) ((B * L) i j) 0 := by
    simp only [Matrix.mul_apply]
    refine HasDerivAt.fun_sum fun a _ => ?_
    simpa only [g.zero,Matrix.mul_one] using (g.deriv 0 i a).mul_const (L a j)
  simp_rw [hl] at h₁
  exact (h₁ i j).unique (h₂ i j)

def appendId (L : Matrix (T × S) X ℂ) (Y : Type) [DecidableEq Y] :
    Matrix (T × S × Y) (X × Y) ℂ :=
  (L ⊗ₖ (1 : CMatrix Y)).submatrix (Equiv.prodAssoc T S Y).symm id

variable [Fintype S] [DecidableEq S] [Fintype T]

omit [Fintype X] [DecidableEq X] [DecidableEq S] in
theorem appendId_gram (L : Matrix (T × S) X ℂ) :
    (appendId L Y)ᴴ * appendId L Y = (Lᴴ * L) ⊗ₖ (1 : CMatrix Y) := by
  rw [appendId,Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]

omit [DecidableEq X] in
theorem appendId_move {L : Matrix (T × S) X ℂ} {B : CMatrix T} {A : CMatrix X}
    (h : L * A = (B ⊗ₖ (1 : CMatrix S)) * L) :
    appendId L Y * (A ⊗ₖ (1 : CMatrix Y)) =
      (B ⊗ₖ (1 : CMatrix (S × Y))) * appendId L Y := by
  rw [appendId,← Matrix.one_kronecker_one,← Matrix.kronecker_assoc',Matrix.submatrix_mul_equiv]
  have he :
      (L ⊗ₖ (1 : CMatrix Y)) * (A ⊗ₖ (1 : CMatrix Y)) =
        ((B ⊗ₖ (1 : CMatrix S)) ⊗ₖ (1 : CMatrix Y)) * (L ⊗ₖ (1 : CMatrix Y)) := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,h]
  rw [← he, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _)]
  simp only [Equiv.coe_refl,Matrix.submatrix_id_id]

end QuantumSwitch.Accuracy.Optimal.Moments
