import Accuracy.Score.HaarMean
import Accuracy.Score.Kernel

/-! # Factoring the averaged raw record by successful word columns -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I A B X : Type}

def columns (H : Matrix X (A × B) ℂ) (a : A) : Matrix X B ℂ :=
  H.submatrix id (Prod.mk a)

theorem columns_mul [Fintype X] (H : Matrix X (A × B) ℂ) (L : CMatrix X) (a : A) :
    columns (L * H) a = L * columns H a := by
  ext
  rfl

theorem columns_sum [Fintype A] [DecidableEq A] [Fintype B]
    (H : Matrix X (A × B) ℂ) (Q : CMatrix B) :
    H * ((1 : CMatrix A) ⊗ₖ Q) * Hᴴ = ∑ a, columns H a * Q * (columns H a)ᴴ := by
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    columns, mul_ite, Finset.sum_ite_irrel]

theorem marginal_sum [Fintype B] {J : Type} (M : J → CMatrix (A × B)) (s : Finset J) :
    partialTraceB (∑ j ∈ s, M j) = ∑ j ∈ s, partialTraceB (M j) := by
  ext i j
  simp only [partialTraceB, Matrix.sum_apply]
  exact Finset.sum_comm

theorem slide [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (L : CMatrix A) (T : CMatrix (I × A)) :
    partialTraceB (((1 : CMatrix I) ⊗ₖ L) * T * ((1 : CMatrix I) ⊗ₖ L)ᴴ) =
      partialTraceB (T * ((1 : CMatrix I) ⊗ₖ (Lᴴ * L))) := by
  ext i j
  have he : ∀ Y : CMatrix (I × A),
      partialTraceB Y i j = (Y * (unit j i ⊗ₖ (1 : CMatrix A))).trace := by
    intro Y
    change _ = (Y * Matrix.kronecker (unit j i) (1 : CMatrix A)).trace
    rw [trace_mul_kronecker_one_right_eq_partialTraceB, unit, Matrix.trace_mul_single]
    simp
  rw [he, he, Matrix.mul_assoc, Matrix.mul_assoc _ T, Matrix.trace_mul_comm,
    Matrix.mul_assoc T, conjTranspose_kronecker, conjTranspose_one]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

variable [Fintype I] [DecidableEq I] {m q : ℕ}

abbrev Branch (I : Type) (m q : ℕ) := Matrix (I × Words m I) (Pairs q I) ℂ

variable [Nonempty I]

def atom (H : Branch I m q) (i : Words q I) : Coeff I m q :=
  columns (H * CFC.sqrt (gram I q)) i

theorem atom_low {H : Branch I m q} {α : ℝ} (hH : low α (Young.Bell.Γ I m) * H = H)
    (i : Words q I) : low α (Young.Bell.Γ I m) * atom H i = atom H i := by
  rw [atom, ← columns_mul, ← Matrix.mul_assoc, hH]

theorem average_raw (H : Branch I m q) (S : CMatrix I) :
    H * (∫ U, particle q S U ∂unitaryHaarMeasure) * Hᴴ =
      ∑ i, density (atom H i) (power q (Sᴴ*S)) := by
  rw [particle_mean]
  have he := columns_sum (H * CFC.sqrt (gram I q)) (power q (Sᴴ*S)ᵀ)
  rw [← power_transpose] at he
  change _ = ∑ i, columns (H * CFC.sqrt (gram I q)) i * (power q (Sᴴ*S))ᵀ *
    (columns (H * CFC.sqrt (gram I q)) i)ᴴ
  rw [← he, conjTranspose_mul]
  simp only [Matrix.mul_assoc, tensorRight, power_transpose]

end QuantumSwitch.Accuracy.Score
