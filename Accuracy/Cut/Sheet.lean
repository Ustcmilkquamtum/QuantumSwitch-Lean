import Accuracy.Score.Purification
import QuantumSwitch.Channels.Code

/-!
# Two reductions of the same purified history

The private reduction retains the reference and all erasure letters.
The visible reduction retains the reference and the designated output.
These reductions agree on total mass, also after a projection on
the output. No private letter is measured.
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {T I Z W B : Type}

abbrev Sheet (I Z T W : Type) := Matrix (I × Z) (T × W) ℂ

def sheet (M : Z → Matrix (T × W) I ℂ) : Sheet I Z T W :=
  Matrix.of fun iz tw => M iz.2 tw iz.1

def publicRows (N : Sheet I Z T W) : Matrix (I × T) (Z × W) ℂ :=
  Matrix.of fun it zw => N (it.1,zw.1) (it.2,zw.2)

def hidden [Fintype T] [Fintype W] (N : Sheet I Z T W) : CMatrix (I × Z) := N * Nᴴ

def visible [Fintype Z] [Fintype W] (N : Sheet I Z T W) : CMatrix (I × T) :=
  publicRows N * (publicRows N)ᴴ

theorem visible_nonneg [Fintype I] [Fintype T] [Fintype Z] [Fintype W] (N : Sheet I Z T W) :
    0 ≤ visible N := (posSemidef_self_mul_conjTranspose _).nonneg

variable [Fintype I] [Fintype Z] [Fintype T] [Fintype W]

theorem hidden_trace (N : Sheet I Z T W) : (hidden N).trace = (visible N).trace := by
  simp only [hidden, visible, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, publicRows, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem hidden_sheet_trace (M : Z → Matrix (T × W) I ℂ) :
    (hidden (sheet M)).trace = ∑ z, (M z * (M z)ᴴ).trace := by
  simp only [hidden, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, sheet, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [DecidableEq I] [DecidableEq W]

def applyOut (U : Matrix B T ℂ) (N : Sheet I Z T W) : Sheet I Z B W :=
  N * (Uᵀ ⊗ₖ (1 : CMatrix W))

omit [Fintype I] [Fintype Z] [DecidableEq I] in
theorem applyOut_entry (U : Matrix B T ℂ) (N : Sheet I Z T W) (iz : I × Z) (bw : B × W) :
    applyOut U N iz bw = ∑ t, U bw.1 t * N iz (t,bw.2) := by
  simp [applyOut, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_comm]

omit [Fintype I] [Fintype Z] [DecidableEq I] in
theorem applyOut_sheet (U : Matrix B T ℂ) (M : Z → Matrix (T × W) I ℂ) :
    applyOut U (sheet M) = sheet fun z => (U ⊗ₖ (1 : CMatrix W)) * M z := by
  ext ⟨i,z⟩ ⟨b,w⟩
  simp [applyOut_entry, sheet, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

omit [Fintype Z] in
theorem applyOut_rows (U : Matrix B T ℂ) (N : Sheet I Z T W) :
    publicRows (applyOut U N) = ((1 : CMatrix I) ⊗ₖ U) * publicRows N := by
  ext ⟨i,b⟩ ⟨z,w⟩
  simp [publicRows, applyOut_entry, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul]

variable [Fintype B]

omit [Fintype I] [DecidableEq I] [Fintype Z] in
theorem applyOut_hidden (U : Matrix B T ℂ) (N : Sheet I Z T W) :
    hidden (applyOut U N) = N * ((Uᴴ * U)ᵀ ⊗ₖ (1 : CMatrix W)) * Nᴴ := by
  rw [hidden, applyOut, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc N,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.transpose_mul, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]

omit [Fintype B] in
theorem applyOut_visible (U : Matrix B T ℂ) (N : Sheet I Z T W) :
    visible (applyOut U N) =
      ((1 : CMatrix I) ⊗ₖ U) * visible N * ((1 : CMatrix I) ⊗ₖ U)ᴴ := by
  rw [visible, applyOut_rows, Matrix.conjTranspose_mul, visible]
  simp only [Matrix.mul_assoc]

variable [DecidableEq T] (V : ReferenceIsometry I T)

omit [Fintype Z] in
theorem hidden_split (N : Sheet I Z T W) :
    hidden (applyOut V.matrixᴴ N) + hidden (applyOut (Code.perp V) N) = hidden N := by
  rw [applyOut_hidden, applyOut_hidden, Matrix.conjTranspose_conjTranspose,
    Code.perp_adjoint, Code.perp_idem, ← Matrix.add_mul, ← Matrix.mul_add,
    ← Matrix.add_kronecker, ← Matrix.transpose_add, Code.perp, add_sub_cancel,
    Matrix.transpose_one, Matrix.one_kronecker_one, Matrix.mul_one]
  rfl

def off : CMatrix (I × T) := (1 : CMatrix I) ⊗ₖ Code.perp V

def gap (K : CMatrix I) : CMatrix (I × T) :=
  ((1 : CMatrix I) ⊗ₖ V.matrix) * (1 - projector K) * ((1 : CMatrix I) ⊗ₖ V.matrix)ᴴ

theorem off_trace (N : Sheet I Z T W) :
    (hidden (applyOut (Code.perp V) N)).trace = (off V * visible N).trace := by
  rw [hidden_trace, applyOut_visible, Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Code.perp_adjoint, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Code.perp_idem]
  rfl

theorem gap_trace {K : CMatrix I} (hK : 0 < (code K).trace.re) (N : Sheet I Z T W) :
    mass (applyOut V.matrixᴴ N - projection K (applyOut V.matrixᴴ N)) =
      (gap V K * visible N).trace.re := by
  rw [gap_mass hK]
  change ((1 - projector K) * visible (applyOut V.matrixᴴ N)).trace.re = _
  rw [applyOut_visible, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    gap, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [Matrix.mul_assoc]

end QuantumSwitch.Accuracy.Cut
