import Accuracy.Optimal.Moderate.Compare
import Accuracy.Optimal.Shared.RouteBound
import Accuracy.Optimal.Shared.RowTail
import Accuracy.Optimal.Shared.ValueBound

/-!
# Two independent components of a private memory

An update couples the new input to one component while projecting
the other onto its admissible subspace.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared
open scoped MatrixOrder ComplexOrder Kronecker

variable {T A B A₁ B₁ A₂ B₂ : Type}

def leftPartLayout (T A B : Type) : T × (A × B) ≃ (T × A) × B :=
  (Equiv.prodAssoc _ _ _).symm

def leftPart (M : Matrix (T × A₁) (T × A) ℂ) (N : Matrix B₁ B ℂ) :
    Matrix (T × A₁ × B₁) (T × A × B) ℂ :=
  (M ⊗ₖ N).submatrix (leftPartLayout _ _ _) (leftPartLayout _ _ _)

theorem leftPart_adjoint (M : Matrix (T × A₁) (T × A) ℂ) (N : Matrix B₁ B ℂ) :
    (leftPart M N)ᴴ = leftPart Mᴴ Nᴴ := by
  rw [leftPart,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker]
  rfl

theorem leftPart_mul [Fintype T] [Fintype A₁] [Fintype B₁]
    (M : Matrix (T × A₂) (T × A₁) ℂ) (N : Matrix B₂ B₁ ℂ)
    (P : Matrix (T × A₁) (T × A) ℂ) (Q : Matrix B₁ B ℂ) :
    leftPart M N * leftPart P Q = leftPart (M * P) (N * Q) := by
  rw [leftPart,leftPart,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul]
  rfl

theorem leftPart_add (M N : CMatrix (T × A)) (P : CMatrix B) :
    leftPart M P + leftPart N P = leftPart (M+N) P := by
  ext i j
  simp [leftPart,Matrix.kroneckerMap_apply,add_mul]

theorem leftPart_sum {R : Type} [Fintype R] (M : R → CMatrix (T × A)) (N : CMatrix B) :
    ∑ r, leftPart (M r) N = leftPart (∑ r, M r) N := by
  ext x y
  simp only [leftPart,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Finset.sum_mul]

theorem leftPart_kron (L : CMatrix T) (M : CMatrix A) (N : CMatrix B) :
    leftPart (L ⊗ₖ M) N = L ⊗ₖ (M ⊗ₖ N) := by
  ext ⟨i,a,b⟩ ⟨j,c,d⟩
  simp [leftPart,leftPartLayout,Matrix.kroneckerMap_apply,mul_assoc]

theorem leftPart_scale (r : ℝ) (L : CMatrix T) (M : CMatrix A) (N : CMatrix B) :
    leftPart (r • (L ⊗ₖ M)) N = (r : ℂ) • (L ⊗ₖ (M ⊗ₖ N)) := by
  rw [← leftPart_kron]
  ext x y
  simp [leftPart,Matrix.kroneckerMap_apply,Complex.real_smul,mul_assoc]

theorem leftPart_mono [Fintype T] [Fintype A] [Fintype B]
    {M N : CMatrix (T × A)} {P : CMatrix B} (h : M ≤ N) (hp : 0 ≤ P) :
    leftPart M P ≤ leftPart N P := by
  rw [Matrix.le_iff]
  exact (Matrix.le_iff.mp (kron_left_mono h hp)).submatrix (leftPartLayout T A B)

def rightPartLayout (T A B : Type) : T × (B × A) ≃ (T × A) × B :=
  { toFun := fun p => ((p.1,p.2.2),p.2.1)
    invFun := fun p => (p.1.1,p.2,p.1.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def rightPart (M : Matrix (T × A₁) (T × A) ℂ) (N : Matrix B₁ B ℂ) :
    Matrix (T × B₁ × A₁) (T × B × A) ℂ :=
  (M ⊗ₖ N).submatrix (rightPartLayout _ _ _) (rightPartLayout _ _ _)

theorem rightPart_adjoint (M : Matrix (T × A₁) (T × A) ℂ) (N : Matrix B₁ B ℂ) :
    (rightPart M N)ᴴ = rightPart Mᴴ Nᴴ := by
  rw [rightPart,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker]
  rfl

theorem rightPart_mul [Fintype T] [Fintype A₁] [Fintype B₁]
    (M : Matrix (T × A₂) (T × A₁) ℂ) (N : Matrix B₂ B₁ ℂ)
    (P : Matrix (T × A₁) (T × A) ℂ) (Q : Matrix B₁ B ℂ) :
    rightPart M N * rightPart P Q = rightPart (M * P) (N * Q) := by
  rw [rightPart,rightPart,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul]
  rfl

theorem rightPart_add (M N : CMatrix (T × A)) (P : CMatrix B) :
    rightPart M P + rightPart N P = rightPart (M+N) P := by
  ext i j
  simp [rightPart,Matrix.kroneckerMap_apply,add_mul]

theorem rightPart_sum {R : Type} [Fintype R] (M : R → CMatrix (T × A)) (N : CMatrix B) :
    ∑ r, rightPart (M r) N = rightPart (∑ r, M r) N := by
  ext x y
  simp only [rightPart,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Finset.sum_mul]

theorem rightPart_kron (L : CMatrix T) (M : CMatrix A) (N : CMatrix B) :
    rightPart (L ⊗ₖ M) N = L ⊗ₖ (N ⊗ₖ M) := by
  ext ⟨i,a,b⟩ ⟨j,c,d⟩
  simp [rightPart,rightPartLayout,Matrix.kroneckerMap_apply,mul_comm,mul_left_comm]

theorem rightPart_scale (r : ℝ) (L : CMatrix T) (M : CMatrix A) (N : CMatrix B) :
    rightPart (r • (L ⊗ₖ M)) N = (r : ℂ) • (L ⊗ₖ (N ⊗ₖ M)) := by
  rw [← rightPart_kron]
  ext x y
  simp [rightPart,Matrix.kroneckerMap_apply,Complex.real_smul,mul_assoc]

theorem rightPart_mono [Fintype T] [Fintype A] [Fintype B]
    {M N : CMatrix (T × A)} {P : CMatrix B} (h : M ≤ N) (hp : 0 ≤ P) :
    rightPart M P ≤ rightPart N P := by
  rw [Matrix.le_iff]
  exact (Matrix.le_iff.mp (kron_left_mono h hp)).submatrix (rightPartLayout T A B)


end QuantumSwitch.Accuracy.Optimal.Moderate
