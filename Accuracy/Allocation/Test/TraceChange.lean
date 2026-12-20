import Accuracy.Allocation.Test.Polarize

/-! # Dimension-free trace bounds for changing two families of vectors -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {J : Type} [Fintype J] {X Y : J → Type} [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)] [∀ j, Fintype (Y j)]
    (A B C D : ∀ j, Matrix (X j) (Y j) ℂ) {a b n ε : ℝ}

theorem cross_total (ha : ∑ j, mass (A j) ≤ a) (hb : ∑ j, mass (B j) ≤ b) :
    ∑ j, traceNorm (A j * (B j)ᴴ) ≤ Real.sqrt a * Real.sqrt b := by
  refine (sum_le_sum fun j _ => purified_cross _ _).trans ?_
  refine (Real.sum_sqrt_mul_sqrt_le _ (fun j => mass_nonneg (A j))
    (fun j => mass_nonneg (B j))).trans ?_
  gcongr

theorem cross_near (hn : 0 ≤ n) (he : 0 ≤ ε)
    (ha : ∑ j, mass (A j - C j) ≤ 16 * n * ε)
    (hb : ∑ j, mass (B j - D j) ≤ 16 * n * ε)
    (hc : ∑ j, mass (C j) ≤ n) (hd : ∑ j, mass (D j) ≤ n) :
    ∑ j, traceNorm (A j * (B j)ᴴ - C j * (D j)ᴴ) ≤ 16*n*ε + 8*n*Real.sqrt ε := by
  let U := fun j => A j - C j
  let V := fun j => B j - D j
  have ht (j : J) : traceNorm (A j * (B j)ᴴ - C j * (D j)ᴴ) ≤
      traceNorm (U j * (V j)ᴴ) + traceNorm (U j * (D j)ᴴ) + traceNorm (C j * (V j)ᴴ) := by
    have heq : A j * (B j)ᴴ - C j * (D j)ᴴ =
        U j * (V j)ᴴ + U j * (D j)ᴴ + C j * (V j)ᴴ := by
      simp only [U,V,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
      abel
    rw [heq]
    exact (traceNorm_add_le ..).trans (add_le_add (traceNorm_add_le ..) le_rfl)
  refine (sum_le_sum fun j _ => ht j).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  refine (add_le_add (add_le_add (cross_total U V ha hb)
    (cross_total U D ha hd)) (cross_total C V hc hb)).trans ?_
  rw [Real.mul_self_sqrt (by positivity),Real.sqrt_mul (by positivity : 0 ≤ 16*n),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),
    show Real.sqrt 16 = 4 by norm_num]
  nlinarith [congrArg (fun t => t * Real.sqrt ε) (Real.sq_sqrt hn)]

end QuantumSwitch.Accuracy.Allocation.Test
