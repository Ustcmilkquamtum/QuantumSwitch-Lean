import Accuracy.Optimal.Directional.Source

/-!
# A positive Bell test as the square of a signed transfer

After hiding the target group, transfers at different sites create
orthogonal target flags. The remaining diagonal of the Gram operator
is exactly the normalized Bell test in the source group.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

def part (n : ℕ) (u : Axes k) (c d : Bit) (i j : Fin k) :=
  collectiveOp n (u.unitOp (c,i) (d,j)) ⊗ₖ (Matrix.single i j (1:ℂ))

theorem parts (n : ℕ) (u : Axes k) (c d : Bit) :
    signedMark n u c d = (k:ℂ)⁻¹ • ∑ i, ∑ j, part n u c d i j := rfl

theorem part_pair (n : ℕ) (u : Axes k) {c d : Bit} (h : c ≠ d) (i j r s : Fin k) :
    (((sieve k d).words n).extend (Fin k)).pull
      ((part n u c d i j)ᴴ * part n u c d r s) =
      if i = r then part n u d d j s else 0 := by
  have hz : (sieve k d).pull (u.unitOp (c,r) (d,s)) = 0 := by
    rw [sieve_unit,ite_eq_right (fun he => h he.1)]
  rw [part,part,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Shadow.pull_tensor,Shadow.collective_gram _ _ _ _ hz,u.unitOp_adjoint,u.unitOp_mul]
  by_cases he : i = r
  · subst r
    simp [sieve_unit,part]
  · have hn : (Matrix.single i j (1:ℂ))ᴴ * Matrix.single r s (1:ℂ) = 0 := by
      ext a b
      simp [Matrix.mul_apply,Matrix.single_apply,ite_and,he]
    rw [ite_eq_right he,hn]
    ext; simp

variable [NeZero k]

theorem positive_as_square (n : ℕ) (u : Axes k) {c d : Bit} (h : c ≠ d) :
    (((sieve k d).words n).extend (Fin k)).pull
      ((signedMark n u c d)ᴴ * signedMark n u c d) = signedMark n u d d := by
  rw [parts,parts,Matrix.conjTranspose_smul,star_inv₀,star_natCast,
    Matrix.smul_mul,Matrix.mul_smul,Shadow.pull_smul,Shadow.pull_smul]
  simp only [Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,Shadow.pull_sum,
    part_pair n u h,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ]
  rw [smul_smul (k:ℂ)⁻¹ (k:ℂ),inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k)),one_smul,
    Finset.sum_comm]

theorem positive_mark (n : ℕ) (u : Axes k) (d : Bit) :
    0 ≤ signedMark n u d d := by
  obtain ⟨c,h⟩ : ∃ c : Bit, c ≠ d := exists_ne d
  rw [← positive_as_square n u h]
  exact Shadow.pull_positive _ (Matrix.posSemidef_conjTranspose_mul_self _).nonneg

end QuantumSwitch.Accuracy.Optimal.Directional
