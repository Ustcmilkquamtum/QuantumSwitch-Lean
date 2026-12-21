import Accuracy.Optimal.Moments.RecordWeight
import QuantumSwitch.Gaussian.Array

/-! # Matrix shears on a directed group block -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Lower Lower.Frame
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {k : ℕ} (c e : Bit)

def inc (k : ℕ) (c : Bit) : Matrix (Data k) (Fin k) ℂ :=
  Matrix.of fun t i => if t = (c,i) then 1 else 0

theorem inc_gram (k : ℕ) : (inc k c)ᴴ * inc k c = 1 := by
  ext i j
  simp [inc,Matrix.mul_apply,Matrix.one_apply,eq_comm (a := j) (b := i)]

theorem inc_cross (k : ℕ) (h : c ≠ e) : (inc k c)ᴴ * inc k e = 0 := by
  ext
  simp [inc,Matrix.mul_apply,Ne.symm h]

theorem inc_norm (k : ℕ) [NeZero k] : ‖inc k c‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (inc k c)
  rw [inc_gram,norm_one] at h
  nlinarith [norm_nonneg (inc k c)]

def off (Z : CMatrix (Fin k)) : CMatrix (Data k) := inc k c * Z * (inc k e)ᴴ

theorem off_entry (Z : CMatrix (Fin k)) (a b : Data k) :
    off c e Z a b = if a.1 = c ∧ b.1 = e then Z a.2 b.2 else 0 := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  simp [off,Matrix.mul_apply,inc,ite_and,ite_mul,apply_ite (starRingEnd ℂ),mul_ite,Finset.sum_ite_irrel]
  by_cases h : b = e <;> simp [h]

theorem off_sq (h : c ≠ e) (Z : CMatrix (Fin k)) : off c e Z * off c e Z = 0 := by
  simp only [off,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (inc k e)ᴴ,inc_cross e c k (Ne.symm h)]
  simp

theorem off_norm [NeZero k] (Z : CMatrix (Fin k)) : ‖off c e Z‖ ≤ ‖Z‖ := by
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose,inc_norm,mul_one]
  exact (Matrix.l2_opNorm_mul _ _).trans_eq (by rw [inc_norm,one_mul])

theorem off_zero (h : c ≠ e) (Z : CMatrix (Fin k)) (i j : Data k) (hij : i.1 = j.1) :
    off c e Z i j = 0 := by
  rw [off_entry,ite_eq_right]
  rintro ⟨hi,hj⟩
  exact h (hi.symm.trans (hij.trans hj))

theorem shear_gram {T : Type} [Fintype T] [DecidableEq T] (B : CMatrix T)
    {η : ℝ} (he : ‖B‖^2 ≤ η) :
    (1+B)ᴴ * (1+B) ≤ 1 + η • (1 : CMatrix T) + (B + Bᴴ) := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self B
  have ht : Bᴴ * B ≤ η • (1 : CMatrix T) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ ((sq_nonneg _).trans he) hp.nonneg).mp
    rw [Matrix.l2_opNorm_conjTranspose_mul_self,← sq]
    exact he
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,add_mul,one_mul,mul_add,mul_one]
  calc
    _ = 1 + Bᴴ * B + (B + Bᴴ) := by abel
    _ ≤ _ := by gcongr

theorem shear_small [NeZero k] (h : c ≠ e) (Z : CMatrix (Fin k)) (t : ℂ)
    {η : ℝ} (he : (‖t‖ * ‖Z‖)^2 ≤ η) :
    ∃ B : CMatrix (Data k), (∀ i j : Data k, i.1 = j.1 → B i j = 0) ∧
      (1+t • off c e Z)ᴴ * (1+t • off c e Z) ≤ 1+η • (1 : CMatrix (Data k)) + B := by
  refine ⟨t • off c e Z + (t • off c e Z)ᴴ,?_,shear_gram _ ?_⟩
  · intro i j hij
    simp [Matrix.conjTranspose_apply,off_zero c e h Z i j hij,off_zero c e h Z j i hij.symm]
  rw [norm_smul]
  exact (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (off_norm c e Z) (norm_nonneg t)) 2).trans he

end QuantumSwitch.Accuracy.Optimal.Moments
