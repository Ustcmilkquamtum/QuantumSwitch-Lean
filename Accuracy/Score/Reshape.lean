import Accuracy.Score.BellMetric

/-!
# The two trace pairings on a coefficient array

The same coefficient H can be indexed by reference and erasure words
on the left, or by reference and successful words on the left. Exchanging
the word indices transposes both metrics. This is the finite-dimensional
form of the success and erasure contractions in the product rule.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I A B : Type}

def turn (H : Matrix (I × A) B ℂ) : Matrix (I × B) A ℂ :=
  Matrix.of fun ib a => H (ib.1,a) ib.2

theorem turn_turn (H : Matrix (I × A) B ℂ) : turn (turn H) = H := rfl

variable [Fintype A] [Fintype B] [DecidableEq I] [Fintype I]

def reduction (H : Matrix (I × A) B ℂ) (P : CMatrix A) (Q : CMatrix B) : CMatrix I :=
  partialTraceB ((H * Qᵀ * Hᴴ) * ((1 : CMatrix I) ⊗ₖ P))

theorem reduction_entry (H : Matrix (I × A) B ℂ) (P : CMatrix A) (Q : CMatrix B)
    (i j : I) :
    reduction H P Q i j =
      ∑ a, ∑ c, ∑ b, ∑ d, H (i,a) d * Q b d * star (H (j,c) b) * P c a := by
  simp [reduction, partialTraceB, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, ite_mul, mul_ite, Finset.sum_mul]

theorem reduction_turn (H : Matrix (I × A) B ℂ) (P : CMatrix A) (Q : CMatrix B) :
    reduction H P Q = reduction (turn H) Q P := by
  ext i j
  rw [reduction_entry, reduction_entry]
  simp only [turn, Matrix.of_apply]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2,c,2,a]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring



theorem reduction_dual (H : Matrix (I × A) B ℂ) (P : CMatrix A) (Q : CMatrix B)
    (T : CMatrix I) :
    (T * reduction H P Q).trace = ((T ⊗ₖ P) * (H * Qᵀ * Hᴴ)).trace := by
  classical
  rw [Matrix.trace_mul_comm, reduction,
    ← trace_mul_kronecker_one_right_eq_partialTraceB,
    Matrix.mul_assoc _ (_ ⊗ₖ _), Matrix.kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_mul_comm]

theorem reduction_trace (H : Matrix (I × A) B ℂ) (P : CMatrix A) (Q : CMatrix B) :
    (reduction H P Q).trace =
      (((1 : CMatrix I) ⊗ₖ P) * (H * Qᵀ * Hᴴ)).trace := by
  simpa using reduction_dual H P Q 1

theorem reduction_test (H : Matrix (I × A) B ℂ) (P : CMatrix A) (Q : CMatrix B)
    (i j : I) :
    reduction H P Q j i = ((unit i j ⊗ₖ P) * (H * Qᵀ * Hᴴ)).trace := by
  simpa [unit, Matrix.trace_single_mul] using reduction_dual H P Q (unit i j)

theorem reduction_add (H : Matrix (I × A) B ℂ) (P R : CMatrix A) (Q : CMatrix B) :
    reduction H (P+R) Q = reduction H P Q + reduction H R Q := by
  rw [reduction, reduction, reduction, Matrix.kronecker_add, Matrix.mul_add,
    partialTraceB_add]

theorem reduction_smul (H : Matrix (I × A) B ℂ) (P : CMatrix A) (Q : CMatrix B) (z : ℂ) :
    reduction H (z • P) Q = z • reduction H P Q := by
  rw [reduction, reduction, Matrix.kronecker_smul, Matrix.mul_smul, partialTraceB_smul]

theorem reduction_sum {J : Type} (H : Matrix (I × A) B ℂ) (P : J → CMatrix A)
    (Q : CMatrix B) (s : Finset J) :
    reduction H (∑ i ∈ s, P i) Q = ∑ i ∈ s, reduction H (P i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => ext; simp [reduction, partialTraceB]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, reduction_add, ih]

theorem reduction_nonneg (H : Matrix (I × A) B ℂ)
    {P : CMatrix A} {Q : CMatrix B} (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    0 ≤ (reduction H P Q).trace.re := by
  classical
  rw [reduction_trace]
  exact pair_nonneg (kron_nonneg zero_le_one hp)
    (hq.posSemidef.transpose.mul_mul_conjTranspose_same H).nonneg

end QuantumSwitch.Accuracy.Score
