import QuantumSwitch.Gaussian.Array

/-! # Squared lengths in rectangular complex matrix calculations -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Gaussian

variable {I J : Type} [Fintype I] [Fintype J]

theorem lengthSq_nonneg (v : I → ℂ) : 0 ≤ lengthSq v := sum_nonneg fun _ _ => sq_nonneg _

theorem lengthSq_inner (v : I → ℂ) : (lengthSq v : ℂ) = star v ⬝ᵥ v := by
  simp [lengthSq,dotProduct,Complex.conj_mul']

theorem lengthSq_smul (z : ℂ) (v : I → ℂ) :
    lengthSq (z • v) = ‖z‖^2 * lengthSq v := by
  simp [lengthSq,Finset.mul_sum,mul_pow]

theorem lengthSq_zero : lengthSq (0 : I → ℂ) = 0 := by simp [lengthSq]

theorem lengthSq_eq_zero (v : I → ℂ) : lengthSq v = 0 ↔ v = 0 := by
  rw [lengthSq_norm,sq_eq_zero_iff,norm_eq_zero]
  exact (WithLp.linearEquiv 2 ℂ (I → ℂ)).symm.map_eq_zero_iff

theorem lengthSq_add_le (v w : I → ℂ) :
    lengthSq (v+w) ≤ 2 * lengthSq v + 2 * lengthSq w := by
  simp only [lengthSq,Pi.add_apply,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v i) (w i)) 2).trans
    (by nlinarith [sq_nonneg (‖v i‖-‖w i‖)])

theorem lengthSq_sum (f : I × J → ℂ) :
    lengthSq f = ∑ i, lengthSq (fun j => f (i,j)) :=
  Fintype.sum_prod_type _

theorem lengthSq_iso [DecidableEq J] (A : Matrix I J ℂ) (ha : Aᴴ * A = 1) (v : J → ℂ) :
    lengthSq (A *ᵥ v) = lengthSq v := by
  apply Complex.ofReal_injective
  rw [lengthSq_inner,lengthSq_inner,star_mulVec,dotProduct_mulVec,vecMul_vecMul,ha,vecMul_one]

theorem lengthSq_mv [DecidableEq J] (A : Matrix I J ℂ) (v : J → ℂ) :
    lengthSq (A *ᵥ v) ≤ ‖A‖^2 * lengthSq v := by
  rw [lengthSq_norm,lengthSq_norm,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)) 2

theorem matrix_le [DecidableEq J] (A : Matrix I J ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : J → ℂ, lengthSq v = 1 → lengthSq (A *ᵥ v) ≤ c) : ‖A‖^2 ≤ c := by
  have hm : ‖action A‖ ≤ Real.sqrt c := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun v hv => ?_
    apply Real.le_sqrt_of_sq_le
    rw [action_apply,← lengthSq_norm]
    exact h v.ofLp (unit_length hv)
  exact (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans_eq (Real.sq_sqrt hc)

theorem lengthSq_dot (x y : I → ℂ) :
    ‖x ⬝ᵥ y‖^2 ≤ lengthSq x * lengthSq y := by
  have h := norm_inner_le_norm (𝕜 := ℂ)
    (WithLp.toLp 2 (star y) : Vec I) (WithLp.toLp 2 x)
  rw [EuclideanSpace.inner_toLp_toLp,star_star] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [mul_pow,← lengthSq_norm,← lengthSq_norm,star_length,mul_comm]

end QuantumSwitch.Gaussian
