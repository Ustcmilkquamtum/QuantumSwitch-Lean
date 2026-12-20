import Paper.Lower.Bell
import Accuracy.Lower.Frame.Coercive

/-!
# Compressing the single-list Gram operator to the hook-content window
-/

namespace QuantumSwitch.Paper.Lower.Coherent

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Young
open QuantumSwitch.Young.Bell
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem tensor_mono {A B : CMatrix X} {C D : CMatrix Y}
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hab : A ≤ B) (hcd : C ≤ D) :
    A ⊗ₖ C ≤ B ⊗ₖ D := by
  have he : B ⊗ₖ D = A ⊗ₖ C + ((B - A) ⊗ₖ C + B ⊗ₖ (D-C)) := by
    rw [← add_assoc,← add_kronecker,add_sub_cancel,← kronecker_add,add_sub_cancel]
  rw [he]
  exact le_add_of_nonneg_right (add_nonneg
    ((sub_nonneg.mpr hab).posSemidef.kronecker hc.posSemidef).nonneg
    ((ha.trans hab).posSemidef.kronecker (sub_nonneg.mpr hcd).posSemidef).nonneg)

omit [Fintype X] [Fintype Y] in
theorem tensor_squares (a : ℝ) (A : CMatrix X) (B : CMatrix Y) :
    (a • A) ⊗ₖ (a • B) = a ^ 2 • (A ⊗ₖ B) := by
  rw [smul_kronecker,kronecker_smul,smul_smul,sq]

theorem compress_gram (M : Matrix Y X ℂ) (P : CMatrix X)
    (hp : Pᴴ = P) (hs : P * P = P) (hc : Commute (Mᴴ * M) P) :
    (M * P)ᴴ * (M * P) = Mᴴ * M * P := by
  rw [conjTranspose_mul,hp,← Matrix.mul_assoc,Matrix.mul_assoc P,← hc.eq,
    Matrix.mul_assoc,hs]

theorem compress_le [DecidableEq X] (M : Matrix Y X ℂ) (P : CMatrix X)
    (hp : Pᴴ = P) (hs : P * P = P) (hc : Commute (Mᴴ * M) P) :
    Mᴴ * M * P ≤ Mᴴ * M := by
  have he := compress_gram M (1-P) (by rw [conjTranspose_sub,conjTranspose_one,hp])
    (by rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hs,sub_self,sub_zero])
    ((Commute.one_right _).sub_right hc)
  rw [Matrix.mul_sub (Mᴴ * M),Matrix.mul_one] at he
  rw [← sub_nonneg,← he]
  exact (posSemidef_conjTranspose_mul_self _).nonneg

variable {R : Type} [Fintype R] [DecidableEq R] {m k : ℕ}

theorem window_pos : 0 ≤ window R m k := by
  have h := (posSemidef_conjTranspose_mul_self (window R m k)).nonneg
  rwa [window_adjoint,window_square] at h

variable [Nonempty R]

theorem window_gram_pos : 0 ≤ gram R m * window R m k := by
  rw [Bell.gram, ← compress_gram _ _ (window_adjoint _) (window_square _) (window_reduces _)]
  exact (posSemidef_conjTranspose_mul_self _).nonneg

theorem window_gram_lo :
    (1 - (k : ℝ) / Fintype.card R) • window R m k ≤ gram R m * window R m k := by
  rw [window,Finset.smul_sum,Matrix.mul_sum]
  apply Finset.sum_le_sum
  intro μ hμ
  refine le_trans ?_ (gram_bounds μ).1
  exact smul_le_smul_of_nonneg_right (sub_le_sub_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.mem_filter.mp hμ).2.2) (by positivity)) _) (occupied_nonneg _)

theorem window_gram_hi :
    gram R m * window R m k ≤ (1 + (k : ℝ) / Fintype.card R) • window R m k := by
  rw [window,Finset.smul_sum,Matrix.mul_sum]
  apply Finset.sum_le_sum
  intro μ hμ
  refine le_trans (gram_bounds μ).2 ?_
  exact smul_le_smul_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.mem_filter.mp hμ).2.1) (by positivity)) _) (occupied_nonneg _)

end

end QuantumSwitch.Paper.Lower.Coherent
