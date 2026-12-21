import Accuracy.Optimal.Shared.Signed.Probe

/-! # The signed block as a compression of a Gaussian matrix coefficient -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Signed
open Lower Lower.Frame Moments Precision Gaussian

variable {T X I : Type} [Fintype T]

theorem expect_tensor {F : (T × T → ℂ) → CMatrix X} {B : CMatrix X}
    (h : Expect F B) (A : CMatrix I) :
    Expect (fun x => F x ⊗ₖ A) (B ⊗ₖ A) := by
  constructor
  · intro i j
    exact (h.int i.1 j.1).mul_const (A i.2 j.2)
  rw [← h.mean]
  ext
  simp [meanMat,integral_mul_const]

theorem kronecker_sum {J : Type} [Fintype J] (A : CMatrix X) (B : J → CMatrix I) :
    A ⊗ₖ (∑ j, B j) = ∑ j, A ⊗ₖ B j := by
  ext
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]

theorem transpose_bound [DecidableEq T] (A : CMatrix T) : ‖Aᵀ‖ ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),sq,← l2_opNorm_conjTranspose_mul_self]
  have he : Aᵀᴴ * Aᵀ = (A*Aᴴ)ᵀ := by rw [transpose_mul]; rfl
  rw [he]
  refine (transpose_norm_psd (Matrix.posSemidef_self_mul_conjTranspose A).nonneg).trans_eq ?_
  simpa only [conjTranspose_conjTranspose,l2_opNorm_conjTranspose,sq] using
    l2_opNorm_conjTranspose_mul_self Aᴴ

variable {k q : ℕ} {c d : Bit} {a : Axes k} {F : Sample k → CMatrix (Tape k q)}

def symbol (c d : Bit) (x : Sample k) : CMatrix (Fin k) :=
  (k:ℝ)⁻¹ • rowBlock c d (collectiveK x)

theorem symbol_le (c d : Bit) (x : Sample k) :
    ‖symbol c d x‖ ≤ (k:ℝ)⁻¹ * ‖portion (collectiveK x) d c‖ := by
  have he : rowBlock c d (collectiveK x) = (portion (collectiveK x) d c)ᵀ := by
    ext i j
    rw [transpose_apply,portion_entry]
    rfl
  rw [symbol,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (transpose_bound _) (by positivity)

theorem symbol_mean (hf : Law (a.rep q) F) (h : c ≠ d) :
    Expect (fun x => F x ⊗ₖ symbol c d x) (signedMark q a c d) := by
  have hm (i j : Fin k) :
      Expect (fun x => F x ⊗ₖ (collectiveK x (d,j) (c,i) • Matrix.single i j 1))
        (collectiveOp q (a.unitOp (c,i) (d,j)) ⊗ₖ Matrix.single i j 1) := by
    have hi := expect_tensor (hf.first (c,i) (d,j)) (Matrix.single i j 1)
    simpa only [center,delta,Prod.mk.injEq,Ne.symm h,false_and,ite_false,mul_zero,
      zero_smul,zero_add,Matrix.smul_kronecker,Matrix.kronecker_smul] using! hi
  have hi := (Expect.sum Finset.univ fun i => Expect.sum Finset.univ fun j => hm i j).scalar
    (k:ℝ)⁻¹
  have he (x : Sample k) :
      rowBlock c d (collectiveK x) = ∑ i, ∑ j,
        collectiveK x (d,j) (c,i) • Matrix.single i j 1 := by
    rw [← rowBlock_sum,Fintype.sum_prod_type]
    rfl
  simp only [symbol,he,Matrix.kronecker_smul,signedMark,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,Complex.coe_smul]
  simpa only [kronecker_sum] using! hi

end QuantumSwitch.Accuracy.Optimal.Shared.Signed
