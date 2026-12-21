import Accuracy.Optimal.Moments.OrbitGram

/-!
# Direct sums of word representations with multiplicities

Each summand can have a different degree. The block calculations
below are also valid for zero-dimensional multiplicity spaces.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Shared
open scoped ComplexConjugate

structure Layers where
  labels : Register
  degree : labels → ℕ

namespace Layers
variable (L : Layers) {T : Type}

abbrev Piece (T : Type) (i : L.labels) := Words (L.degree i) T
abbrev Space (T : Type) := Σ i : L.labels, L.Piece T i

def diag (M : ∀ i, CMatrix (L.Piece T i)) : CMatrix (L.Space T) :=
  Matrix.blockDiagonal' M

def action (A : CMatrix T) : CMatrix (L.Space T) :=
  L.diag (fun i => power (L.degree i) A)

def gen [DecidableEq T] (A : CMatrix T) : CMatrix (L.Space T) :=
  L.diag (fun i => collectiveOp (L.degree i) A)

def block (M : CMatrix (L.Space T)) (i j : L.labels) : Matrix (L.Piece T i) (L.Piece T j) ℂ :=
  M.submatrix (Sigma.mk i) (Sigma.mk j)

@[simp] theorem diag_same (M : ∀ i, CMatrix (L.Piece T i)) (i : L.labels) (x y : L.Piece T i) :
    L.diag M ⟨i,x⟩ ⟨i,y⟩ = M i x y := Matrix.blockDiagonal'_apply_eq _ _ _ _

theorem diag_ne (M : ∀ i, CMatrix (L.Piece T i)) {i j : L.labels}
    (h : i ≠ j) (x : L.Piece T i) (y : L.Piece T j) :
    L.diag M ⟨i,x⟩ ⟨j,y⟩ = 0 := Matrix.blockDiagonal'_apply_ne _ x y h

theorem diag_adjoint (M : ∀ i, CMatrix (L.Piece T i)) :
    (L.diag M)ᴴ = L.diag (fun i => (M i)ᴴ) := Matrix.blockDiagonal'_conjTranspose M

theorem action_adjoint (A : CMatrix T) : (L.action A)ᴴ = L.action Aᴴ := by
  simp only [action,diag_adjoint,power_adjoint]

theorem action_one [DecidableEq T] : L.action (1 : CMatrix T) = 1 := by
  simp only [action,power_one,diag]
  exact Matrix.blockDiagonal'_one

variable [Fintype T]

theorem diag_mul (M N : ∀ i, CMatrix (L.Piece T i)) :
    L.diag M * L.diag N = L.diag (fun i => M i * N i) :=
  (Matrix.blockDiagonal'_mul _ _).symm

theorem action_mul (A B : CMatrix T) :
    L.action A * L.action B = L.action (A * B) := by
  simp only [action,diag_mul,power_mul]

theorem diag_mulVec (M : ∀ i, CMatrix (L.Piece T i)) (v : L.Space T → ℂ)
    (i : L.labels) (x : L.Piece T i) :
    (L.diag M *ᵥ v) ⟨i,x⟩ = (M i *ᵥ fun y => v ⟨i,y⟩) x := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp [Matrix.mulVec,dotProduct]
  · intro j _ hj
    simp [L.diag_ne M (Ne.symm hj)]
  · simp

theorem mul_diag_block (M : CMatrix (L.Space T)) (A : ∀ i, CMatrix (L.Piece T i))
    (i j : L.labels) :
    L.block (M * L.diag A) i j = L.block M i j * A j := by
  ext x y
  rw [block,Matrix.submatrix_apply,Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single j]
  · simp [block, Matrix.mul_apply]
  · intro a _ h
    simp [L.diag_ne A h]
  · simp

theorem diag_mul_block (M : CMatrix (L.Space T)) (A : ∀ i, CMatrix (L.Piece T i))
    (i j : L.labels) :
    L.block (L.diag A * M) i j = A i * L.block M i j := by
  ext x y
  rw [block,Matrix.submatrix_apply,Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp [block, Matrix.mul_apply]
  · intro a _ h
    simp [L.diag_ne A (Ne.symm h)]
  · simp

theorem commutes (M : CMatrix (L.Space T)) (A : ∀ i, CMatrix (L.Piece T i))
    (h : ∀ i j, L.block M i j * A j = A i * L.block M i j) :
    Commute M (L.diag A) := by
  unfold Commute SemiconjBy
  ext ⟨i,x⟩ ⟨j,y⟩
  change L.block _ i j x y = L.block _ i j x y
  rw [mul_diag_block,diag_mul_block,h]

end Layers
end QuantumSwitch.Accuracy.Optimal.Moments
