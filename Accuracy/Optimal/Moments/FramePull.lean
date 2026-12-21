import Accuracy.Optimal.Moments.Holomorphic
import Accuracy.Optimal.Moments.Blocks

/-! # The change in the single-call Gram matrix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments.Slot
open QIT Matrix Lower Lower.Frame
open scoped Kronecker ComplexConjugate

variable {k : ℕ} {X Y : Register} (S : Slot k X Y)

def pull : CMatrix (Data k) →ₗ[ℂ] CMatrix X where
  toFun A := ∑ i, ∑ j, A i j • (S.preᴴ * S.hit i j)
  map_add' A B := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a A := by simp [mul_smul,Finset.smul_sum]

theorem pull_def (A : CMatrix (Data k)) :
    S.pull A = ∑ i, ∑ j, A i j • (S.preᴴ * S.hit i j) := rfl

theorem frame_shift (A : CMatrix (Data k)) :
    S.frame (1+A) = 1 + ∑ i, ∑ j, A i j • S.d i j := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b
  · subst b
    by_cases ha : S.active a <;>
      simp [frame,d,Matrix.sum_apply,ha,Matrix.one_apply,ite_and,Finset.sum_ite_irrel]
  simp [frame,d,Matrix.sum_apply,h]

theorem hit_frame (i j : Data k) :
    ((1 : CMatrix (Release k)) ⊗ₖ S.d i j) * S.pre = S.hit i j := by
  ext ⟨r,w⟩ x
  rw [S.hit_eq]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,record,
    ite_mul,Finset.sum_ite_irrel]

theorem frame_shift_pre (A : CMatrix (Data k)) :
    ((1 : CMatrix (Release k)) ⊗ₖ S.frame (1+A)) * S.pre =
      S.pre + ∑ i, ∑ j, A i j • S.hit i j := by
  have he : ((1 : CMatrix (Release k)) ⊗ₖ S.frame (1+A)) =
      1 + ∑ i, ∑ j, A i j • ((1 : CMatrix (Release k)) ⊗ₖ S.d i j) := by
    rw [frame_shift]
    ext ⟨r,a⟩ ⟨t,b⟩
    by_cases h : r = t <;> simp [Matrix.kroneckerMap_apply,Matrix.sum_apply,Matrix.one_apply,h]
  rw [he]
  simp only [Matrix.add_mul,Matrix.one_mul,Matrix.sum_mul,Matrix.smul_mul,hit_frame]

theorem plug_gram (h : S.Isometric) (V : Basis k) (g A : CMatrix (Data k))
    (hg : gᴴ * g = 1+A) : (S.plug (V.val*g))ᴴ * S.plug (V.val*g) = 1 + S.pull A := by
  have hj : (S.post * S.frame (V.val*g))ᴴ * (S.post * S.frame (V.val*g)) = S.frame (1+A) := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ S.postᴴ,
      h.2, Matrix.mul_one,← S.frame_mul,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (S.frame V.val)ᴴ,S.frame_iso,Matrix.mul_one,frame_adjoint,frame_mul,hg]
  rw [plug,install,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_assoc,Matrix.mul_assoc _ (_ ⊗ₖ _) (_ ⊗ₖ _),
    ← Matrix.mul_kronecker_mul,hj,Matrix.one_mul,Matrix.mul_assoc,frame_shift_pre,pull_def]
  simp only [Matrix.mul_add,Matrix.mul_sum,Matrix.mul_smul,h.1]

end QuantumSwitch.Accuracy.Optimal.Moments.Slot
