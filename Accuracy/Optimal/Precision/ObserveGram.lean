import Accuracy.Optimal.Precision.ShowB

/-! # Rank-one source choices with the A tape left untouched -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ} [NeZero k] [NeZero K]

open Shared Shared.ColumnSite
namespace Setting
variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

variable (J : Readout k (S.Rest C a)) (z : J.labels)

def chooseY : Matrix (Tape k q × J.dest z) (Fin k × S.Evidence C a) ℂ :=
  Matrix.of fun x u => conj (J.dir z u.1) * S.observe C a J z x u.2

theorem chooseY_apply (f : Fin k → S.Evidence C a → ℂ) :
    S.chooseY C a J z *ᵥ Function.uncurry f =
      S.observe C a J z *ᵥ ∑ i, conj (J.dir z i) • f i := by
  funext x
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,Finset.sum_apply,Pi.smul_apply]
  simp only [chooseY,
    smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.of_apply,
    Function.uncurry_apply_pair,Finset.mul_sum,mul_assoc]

theorem observe_gram (u v : S.Evidence C a) :
    ((S.observe C a J z)ᴴ * S.observe C a J z) u v =
      (1 : CMatrix (Tape k q)) (S.dropTape C a u).1 (S.dropTape C a v).1 *
        ((J.K z)ᴴ * J.K z) (S.dropTape C a u).2 (S.dropTape C a v).2 := by
  rw [observe,Iso.perm_gram,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,Matrix.one_mul]
  rfl

theorem chooseY_gram :
    S.addTape C a (ray (J.dir z) ⊗ₖ ((J.K z)ᴴ * J.K z)) =
      (S.chooseY C a J z)ᴴ * S.chooseY C a J z := by
  ext ⟨y,u⟩ ⟨w,v⟩
  simp only [addTape,Matrix.submatrix_apply,join3_entry,arrange,
    Matrix.kroneckerMap_apply,ray,Matrix.vecMulVec_apply,Pi.star_apply]
  rw [mul_right_comm,mul_assoc,← S.observe_gram C a J z u v]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,chooseY,Matrix.of_apply,
    Finset.mul_sum,star_mul',starRingEnd_apply,star_star]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
