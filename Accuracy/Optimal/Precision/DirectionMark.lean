import Accuracy.Optimal.Precision.BankHistory

/-!
# Directed private marks and their adjoints
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Shared

theorem expose_star (D : CMatrix (Record k)) : (expose D)ᴴ = expose Dᴴ := by
  ext (i|i) (j|j) <;> simp [expose,Matrix.conjTranspose_apply]

def aUnit (K : ℕ) (B : ℝ) (c d : Bit) (l m : Pair k) :=
  aProbe K B c d (unit (l.1,m.1) (l.2,m.2))

theorem twin_unit (l m : Pair k) :
    unit (l.1,m.1) (l.2,m.2) = columnUnit l ⊗ₖ columnUnit m := by
  rcases l with ⟨a,b⟩
  rcases m with ⟨c,d⟩
  ext ⟨x,y⟩ ⟨i,j⟩
  simp [unit,columnUnit,unitEntry,Matrix.single_apply,ite_and]
  split_ifs <;> simp_all

theorem aUnit_star (K : ℕ) (B : ℝ) (c d : Bit) (l m : Pair k) :
    (aUnit K B c d l m)ᴴ = aUnit K B d c l.swap m.swap := by
  have hh : star (fee K B) = fee K B := by simp [fee,mul_comm]
  rw [aUnit,aUnit,aProbe,aProbe,expose_star,Matrix.conjTranspose_smul,hh,move_adjoint,
    twin_unit,twin_unit,Matrix.conjTranspose_kronecker,Lens.col_adjoint,Lens.col_adjoint]

theorem traceRatio_real (D : Bank k K) : star (traceRatio D.By) = traceRatio D.By := by
  have h : D.Byᴴ = D.By := (D (byKey K)).alive.proj.isSelfAdjoint
  have ht : star D.By.trace = D.By.trace := by rw [← Matrix.trace_conjTranspose,h]
  rw [traceRatio,star_pow,star_div₀,star_natCast,ht]

theorem bProbe_star (D : Bank k K) (c d : Bit) (l m : Pair k) :
    (bProbe D.By c d l m)ᴴ = bProbe D.By d c l.swap m.swap := by
  have hh : star (3 * traceRatio D.By) = 3 * traceRatio D.By := by
    rw [star_mul,traceRatio_real,mul_comm]
    norm_num
  rw [bProbe,bProbe,expose_star,Matrix.conjTranspose_smul,hh,move_adjoint,
    Matrix.conjTranspose_kronecker,Lens.col_adjoint,Lens.col_adjoint]

end QuantumSwitch.Accuracy.Optimal.Precision
