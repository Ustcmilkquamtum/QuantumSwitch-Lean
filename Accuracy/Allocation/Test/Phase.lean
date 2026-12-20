import Accuracy.Allocation.Test.Isolate

/-! # Contractivity of the two-color Kraus operator for every phase -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

def direct (C : Layout I T) (d : Color) := rotate C d 1

def phaseOp (C : Layout I T) (z : ℂ) := bitScale • (direct C 0 + z • direct C 1)

theorem direct_norm (C : Layout I T) (d : Color) : ‖direct C d‖ ≤ 1 :=
  partial_norm (rot_partial C d 1)

theorem direct_gram (C : Layout I T) (d : Color) :
    direct C d * (direct C d)ᴴ = (read C.F)ᴴ * read C.F := by
  simp only [direct,rotate,Matrix.mul_one,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (read (C.E d)),read_iso (E_inj C d),Matrix.one_mul]

theorem direct_orth (C : Layout I T) {d e : Color} (h : d ≠ e) :
    direct C d * (direct C e)ᴴ = 0 := by
  have h₀ : read (C.E d) * (read (C.E e))ᴴ = 0 := by
    ext i j
    rw [read_eval]
    simp [read,flag_inj,Ne.symm h]
  simp only [direct,rotate,Matrix.mul_one,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (read (C.E d)),h₀,Matrix.zero_mul,Matrix.mul_zero]

theorem phase_gram (C : Layout I T) (z : ℂ) (hz : ‖z‖ = 1) :
    phaseOp C z * (phaseOp C z)ᴴ = (read C.F)ᴴ * read C.F := by
  have hzz : star z * z = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    simp
  have he : (direct C 0 + z • direct C 1) * (direct C 0 + z • direct C 1)ᴴ =
      (2:ℂ) • ((read C.F)ᴴ * read C.F) := by
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.add_mul,
      Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hzz,one_smul,
      direct_orth C (show (0:Color) ≠ 1 by decide),direct_orth C (show (1:Color) ≠ 0 by decide),
      smul_zero,zero_add,add_zero,direct_gram,two_smul ℂ]
  rw [phaseOp,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,he,
    show star bitScale = bitScale from bell_real,smul_smul,half,inv_smul_smul₀ (by norm_num)]

theorem phase_norm (C : Layout I T) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖phaseOp C z‖ ≤ 1 := by
  rw [← l2_opNorm_conjTranspose,TwoSided.opNorm_le_one_iff_gram_le_one,
    Matrix.conjTranspose_conjTranspose,phase_gram C z hz]
  exact (TwoSided.opNorm_le_one_iff_gram_le_one _).mp (read_norm (F_inj C))

theorem direct_F (C : Layout I T) (d : Color) (X : CMatrix T) (l : I) (y : T) :
    (direct C d * X) (C.F l) y = X (C.E d l) y := by
  simp [direct,rot_product,Matrix.one_apply,ite_mul]

end QuantumSwitch.Accuracy.Allocation.Test
