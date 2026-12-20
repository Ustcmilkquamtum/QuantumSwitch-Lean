import Accuracy.Blocks.Qubit

/-! # Qubit decay and the two forbidden rows of its Bell return -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Score

abbrev Pair := Q × Q
abbrev Probe := Matrix Unit Pair ℂ

def survival (z : ℂ) : CMatrix Q := Matrix.diagonal (fun i => if i = 0 then 1 else z)
def loss (z : ℂ) : ℝ := 1 - ‖z‖^2
def decay (z : ℂ) : CMatrix Q :=
  Matrix.diagonal (fun i => if i = 0 then 0 else (Real.sqrt (loss z) : ℂ))

theorem loss_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ loss z := by
  unfold loss
  nlinarith [norm_nonneg z]

theorem decay_gram {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (decay z)ᴴ * decay z = (loss z : ℂ) • Matrix.single (1 : Q) (1 : Q) (1 : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q,decay,Matrix.mul_apply,Matrix.diagonal_apply,
      ← sq,← Complex.ofReal_pow,Real.sq_sqrt (loss_nonneg hz)]

theorem decay_tp {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (survival z)ᴴ * survival z + (decay z)ᴴ * decay z = 1 := by
  rw [decay_gram hz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q,survival,loss,Complex.conj_mul']

theorem decay_bound {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (decay z)ᴴ * decay z ≤ loss z • (1 : CMatrix Q) := by
  rw [decay_gram hz,real_smul]
  exact smul_le_smul_of_nonneg_left (flag_good (1 : Q)).2 (loss_nonneg hz)

def entry (x : Pair) : Probe := Matrix.single () x 1
def forbidden (z : ℂ) := entry (1,1) - z • entry (0,0)

theorem entry_norm (x : Pair) : entry x * (entry x)ᴴ = 1 := by
  simp [entry,Matrix.conjTranspose_single]
  ext
  simp

theorem forbidden_norm (z : ℂ) :
    forbidden z * (forbidden z)ᴴ = ((1 + ‖z‖^2 : ℝ) : ℂ) • (1 : CMatrix Unit) := by
  ext
  simp [forbidden,entry,Q,Pair,Matrix.mul_apply,Matrix.single_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  ring

theorem entry_mul {X : Type} (x : Pair) (M : Matrix Pair X ℂ) (i : Unit) (j : X) :
    (entry x * M) i j = M x j := by
  simp [entry,Matrix.mul_apply,Matrix.single_apply,ite_mul]

theorem support {z : ℂ} (hz : ‖z‖ ≤ 1) :
    entry (0,1) * bare (survival z) (decay z) = 0 ∧
    forbidden z * bare (survival z) (decay z) = 0 := by
  have hu : entry (0,1) * ket (survival z) = 0 := by
    ext
    simp [entry_mul,ket,kappa,survival,Matrix.diagonal_apply]
  have hv : forbidden z * ket (survival z) = 0 := by
    rw [forbidden,Matrix.sub_mul,Matrix.smul_mul]
    ext
    simp [entry_mul,ket,kappa,survival,Matrix.diagonal_apply,mul_comm]
  have hh (i j : Q) (hi : i = 0 ∨ j = 1) :
      entry (i,j) * (code (decay z) ⊗ₖ Matrix.single (0 : Q) (0 : Q) (1 : ℂ)) = 0 := by
    ext x ⟨r,t⟩
    rcases hi with rfl|rfl <;> simp [entry_mul,code,decay_gram hz,Matrix.single_apply]
  simp only [bare,Matrix.mul_add,← Matrix.mul_assoc,hu,hv,Matrix.zero_mul,zero_add]
  rw [forbidden,Matrix.sub_mul,Matrix.smul_mul,hh 1 1 (Or.inr rfl),hh 0 0 (Or.inl rfl),
    hh 0 1 (Or.inl rfl),smul_zero,sub_zero]
  exact ⟨rfl,rfl⟩

end QuantumSwitch.Accuracy.Blocks
