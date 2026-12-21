import Accuracy.Optimal.Moments.Initialize
import Accuracy.Optimal.Shared.RowTail

/-! # The full first-row cutoff on all tensor degrees -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open Young

def oversized (L : Layers) (k h : ℕ) : CMatrix (L.Space (Data k)) :=
  L.diag fun i => 1 - rowCut (Data k) (L.degree i) h

def onFrame (X : Register) (n : ℕ) (M : CMatrix (L.Space (Data k))) :
    CMatrix (X × Cloud L k n) :=
  liftOp X (M ⊗ₖ (1 : CMatrix (Tape k n)))

def rowAbove (L : Layers) (k n h : ℕ) (X : Register) : CMatrix (X × Cloud L k n) :=
  onFrame X n (oversized L k h)

variable (L : Layers) (k n h : ℕ) (X : Register)

theorem oversized_product :
    (oversized L k h)ᴴ * oversized L k h = oversized L k h := by
  simp only [oversized,Layers.diag_adjoint,Layers.diag_mul,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,rowCut_adjoint,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,rowCut_square,sub_self,sub_zero]

theorem row_project : IsStarProjection (rowAbove L k n h X) := by
  have he : (rowAbove L k n h X)ᴴ * rowAbove L k n h X = rowAbove L k n h X := by
    rw [rowAbove,onFrame,lift_adj,← lift_mul,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,oversized_product]
  have hh : (rowAbove L k n h X)ᴴ = rowAbove L k n h X := by
    simp only [rowAbove,onFrame,lift_adj,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      oversized,Layers.diag_adjoint,Matrix.conjTranspose_sub,rowCut_adjoint]
  rw [hh] at he
  exact ⟨he,hh⟩

theorem oversized_frame (i j : Data k) :
    Commute (oversized L k h) ((L.rep (Data k)).unit i j) := by
  change Commute (oversized L k h) (L.gen (Matrix.single i j 1))
  unfold Commute SemiconjBy oversized Layers.gen
  rw [L.diag_mul,L.diag_mul]
  refine congrArg L.diag (funext fun l => ?_)
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
  exact congrArg (_ - ·) (rowCut_natural _ (fun g => (wires_collective g _).eq) _)

theorem oversized_commute (r : ℕ) : Commute (oversized L k h) (oversized L k r) := by
  unfold Commute SemiconjBy oversized
  rw [L.diag_mul,L.diag_mul]
  refine congrArg L.diag (funext fun l => ?_)
  have hc : Commute (rowCut (Data k) (L.degree l) h) (rowCut (Data k) (L.degree l) r) :=
    rowCut_natural _ (fun g => (rowCut_perm _ _ _ g).symm.eq) _
  exact ((Commute.one_left _).sub_left
    ((Commute.one_right _).sub_right hc)).eq

variable {L k}
theorem diag_order {A B : ∀ i, CMatrix (L.Piece (Data k) i)} (h : ∀ i, A i ≤ B i) :
    L.diag A ≤ L.diag B := by
  let D := fun i => CFC.sqrt (B i - A i)
  have he (i) : (D i)ᴴ * D i = B i - A i := by
    rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _
      (sub_nonneg.mpr (h i))]
  have hp := (Matrix.posSemidef_conjTranspose_mul_self (L.diag D)).nonneg
  rw [L.diag_adjoint,L.diag_mul] at hp
  rw [← sub_nonneg]
  simp only [he] at hp
  change 0 ≤ Matrix.blockDiagonal' (B - A) at hp
  rw [Matrix.blockDiagonal'_sub] at hp
  exact hp

theorem diag_scale (b : ℝ) (A : ∀ i, CMatrix (L.Piece (Data k) i)) :
    b • L.diag A = L.diag fun i => b • A i := by
  change b • Matrix.blockDiagonal' A = Matrix.blockDiagonal' (b • A)
  rw [Matrix.blockDiagonal'_smul]

theorem diag_sum {I : Type} [Fintype I] (A : I → ∀ i, CMatrix (L.Piece (Data k) i)) :
    ∑ z, L.diag (A z) = L.diag fun i => ∑ z, A z i := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases he : i = j
  · subst j; simp only [Matrix.sum_apply,Layers.diag_same]
  simp only [Matrix.sum_apply,L.diag_ne _ he,Finset.sum_const_zero]

end QuantumSwitch.Accuracy.Optimal.Sectors
