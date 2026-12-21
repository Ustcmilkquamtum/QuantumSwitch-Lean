import Accuracy.Optimal.Moments.ScaleChoice

/-! # Discounting exactly the newly selected record -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

def strengthChange {I : Type} [DecidableEq I] (Q : CMatrix I) (s : ℝ) :=
  1 + (Real.exp s - 1) • Q

variable {I : Type} [Fintype I] [DecidableEq I] {Q B : CMatrix I}

theorem strength_add (hq : Q*Q = Q) (s t : ℝ) :
    strengthChange Q s * strengthChange Q t = strengthChange Q (s+t) := by
  rw [strengthChange,strengthChange,strengthChange,add_mul,one_mul,mul_add,mul_one,
    Matrix.smul_mul,Matrix.mul_smul,hq,smul_smul,Real.exp_add,add_assoc,← add_smul,← add_smul,
    show (Real.exp t-1)+((Real.exp s-1)+(Real.exp s-1)*(Real.exp t-1)) =
      Real.exp s*Real.exp t-1 by ring]

omit [Fintype I] in
@[simp] theorem strength_zero (Q : CMatrix I) : strengthChange Q 0 = 1 := by
  simp [strengthChange]

omit [Fintype I] in
theorem strength_adj (hq : Qᴴ = Q) (s : ℝ) :
    (strengthChange Q s)ᴴ = strengthChange Q s := by
  rw [strengthChange,Matrix.conjTranspose_add,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,
    star_trivial,hq]

theorem strength_comm (hc : Commute Q B) (s : ℝ) :
    Commute (strengthChange Q s) B := by
  unfold Commute SemiconjBy strengthChange
  rw [add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,hc.eq]

theorem discount_energy (v : I → ℂ) (s : ℝ) (hq : Qᴴ = Q) (hp : Q*Q = Q)
    (hc : Commute Q B) :
    energy B (strengthChange Q (-s/2) *ᵥ v) = energy B v - loss s*energy B (Q *ᵥ v) := by
  rw [energy_pull,strength_adj hq,(strength_comm hc _).eq,mul_assoc,strength_add hp,
    show -s/2 + -s/2 = -s by ring,strengthChange,mul_add,mul_one,Matrix.mul_smul,
    energy_add,energy_scalar,energy_pull B,hq,hc.eq,mul_assoc,hp,loss]
  ring

theorem discount_weight (v : I → ℂ) (s : ℝ) (hq : Qᴴ = Q) (hp : Q*Q = Q) :
    weight (strengthChange Q (-s/2) *ᵥ v) = weight v - loss s*weight (Q *ᵥ v) := by
  simpa only [energy_one] using discount_energy v s hq hp (Commute.one_right _)

omit [Fintype H] in
theorem spect_strength (A : CMatrix X) (s : ℝ) :
    spect H (strengthChange A s) = strengthChange (spect H A) s := by
  rw [spect,strengthChange,Matrix.add_kronecker,Matrix.smul_kronecker,
    Matrix.one_kronecker_one,strengthChange,spect]

end QuantumSwitch.Accuracy.Optimal.Moments
