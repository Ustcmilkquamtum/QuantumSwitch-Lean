import QuantumSwitch.Haar.SwapAverage
import QuantumSwitch.Haar.ChannelCost

/-!
# Pulling the output swap back through both copies of one channel
-/

open QIT Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Swap

variable {K R I : Type} [Fintype K] [DecidableEq K] [Fintype I]

def flip (K : Type) [DecidableEq K] : CMatrix (K × K) :=
  (1 : CMatrix (K × K)).submatrix Prod.swap id

theorem flip_left (M : CMatrix (K × K)) : flip K * M = M.submatrix Prod.swap id :=
  Matrix.one_submatrix_mul Prod.swap (Equiv.refl _) M

theorem flip_right (M : CMatrix (K × K)) : M * flip K = M.submatrix id Prod.swap :=
  Matrix.mul_submatrix_one (Equiv.prodComm K K) id M

theorem flip_sq : flip K * flip K = 1 := by
  rw [flip_left]
  rfl

theorem flip_tensor (A B : CMatrix K) : flip K * (A ⊗ₖ B) * flip K = B ⊗ₖ A := by
  rw [flip_left,flip_right]
  ext x y
  exact mul_comm _ _

theorem flip_trace : (flip K).trace = (Fintype.card K : ℂ) := by
  rw [Matrix.trace,Fintype.sum_prod_type]
  simp [flip,Matrix.one_apply,eq_comm]

def two (A B M : CMatrix K) : CMatrix K := Aᴴ * M * B

def pull (A : I → CMatrix K) : CMatrix (K × K) →ₗ[ℂ] CMatrix (K × K) where
  toFun M := ∑ j, ∑ i, two (A i ⊗ₖ A j) (A i ⊗ₖ A j) M
  map_add' M N := by simp only [two,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' a M := by
    simp only [two,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply,Finset.smul_sum]

omit [DecidableEq K] in
theorem pull_apply (A : I → CMatrix K) (M : CMatrix (K × K)) :
    pull A M = ∑ j, ∑ i, (A i ⊗ₖ A j)ᴴ * M * (A i ⊗ₖ A j) := rfl

theorem pull_tp (A : I → CMatrix K) :
    pull A 1 = (∑ i, (A i)ᴴ * A i) ⊗ₖ (∑ i, (A i)ᴴ * A i) := by
  rw [pull_apply]
  simp only [Matrix.mul_one,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  ext x y
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul_sum,Finset.sum_comm]

variable [Fintype R]

theorem tp (W : StiefelArray K R) (hw : Wᴴ * W = 1) :
    (∑ i, (opBlock W i)ᴴ * opBlock W i) = 1 := by
  rw [← hw]
  ext x y
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type_right,
    opBlock,Matrix.of_apply]

theorem pull_one (W : StiefelArray K R) (hw : Wᴴ * W = 1) :
    pull (opBlock W) 1 = 1 := by
  rw [pull_tp,tp W hw,Matrix.one_kronecker_one]

theorem pull_flip (W : StiefelArray K R) (a b c d : K) :
    pull (opBlock W) (flip K) (a,b) (c,d) =
      ∑ y : K × R, ∑ x : K × R,
        conj (W x a * W y b) * (W (y.1,x.2) c * W (x.1,y.2) d) := by
  rw [pull_apply]
  simp only [Matrix.mul_assoc,flip_left,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.submatrix_apply,Matrix.kroneckerMap_apply,opBlock,Matrix.of_apply,id_eq,
    Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  rfl

variable [DecidableEq R] (ι : K ↪ K × R)

theorem pull_continuous :
    Continuous (fun U : Frame (K × R) => pull (opBlock (cols ι U)) (flip K)) := by
  apply continuous_matrix
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp only [pull_flip,cols,Matrix.submatrix_apply,id_eq]
  exact continuous_finsetSum _ (fun _ _ => continuous_finsetSum _ (fun _ _ =>
    ((continuous_subtype_val.matrix_elem _ _).mul
      (continuous_subtype_val.matrix_elem _ _)).star.mul
    ((continuous_subtype_val.matrix_elem _ _).mul (continuous_subtype_val.matrix_elem _ _))))

end QuantumSwitch.Haar.Swap
