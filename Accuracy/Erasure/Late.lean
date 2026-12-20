import Accuracy.Erasure.Theorem
import Accuracy.Cut.Transfer

/-! # The delayed Bell input in the coherent timing test -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure
open Cut Score

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
/-- If the Bell half is still with the user at the cut, the subsequent
isometry on all systems other than R and the stopped private records Z
cannot correlate those records with R. The columns of a sheet are in the
dual convention, hence the suffix acts by right multiplication by Sᴴ. -/
theorem delayed {D H B Z : Type} [Fintype D] [DecidableEq D] [Fintype H]
    [DecidableEq H] [Fintype B] (V : ReferenceIsometry I D) (P : Matrix Z H ℂ)
    (S : Matrix B (D × H) ℂ) (hs : Sᴴ * S = 1) :
    let G := ((bell V)ᵀ ⊗ₖ P) * Sᴴ
    G * Gᴴ = mixed I ⊗ₖ (P * Pᴴ) := by
  dsimp only
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ Sᴴ S,hs,Matrix.mul_one,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,← Matrix.transpose_mul,bell_gram]
  simp [mixed]

variable {J : Type} [Fintype J] {Z B : J → Type} [∀ j, Fintype (Z j)]
  [∀ j, DecidableEq (Z j)] [∀ j, Fintype (B j)]

/-- The amplitudes of the two coherent branches are blocked by the same
dephased patterns. The negative outcome has blocked amplitudes (F−G)/2. -/
theorem late (F G : ArrayM (fun j => I × Z j) B) {ε : ℝ}
    (hf : energy F = 1) (hg : energy G = 1)
    (hind : ∀ j, ∃ ρ : CMatrix (Z j), G j * (G j)ᴴ = mixed I ⊗ₖ ρ)
    (ht : energy (F-G) / 4 ≤ ε) :
    (∑ j, traceNorm (decouple (F j * (F j)ᴴ))) ≤ 8 * Real.sqrt ε := by
  have hd : Real.sqrt (energy (F-G)) ≤ 2 * Real.sqrt ε := by
    have he : 0 ≤ ε := (div_nonneg (energy_nonneg _) (by norm_num : (0:ℝ) ≤ 4)).trans ht
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow, Real.sq_sqrt he]
    linarith
  have hi (j : J) :
      traceNorm (decouple (F j * (F j)ᴴ)) ≤
      2 * ((Real.sqrt (mass (F j)) + Real.sqrt (mass (G j))) *
        Real.sqrt (mass ((F-G) j))) := by
    obtain ⟨ρ,hρ⟩ := hind j
    have hz : decouple (G j * (G j)ᴴ) = 0 := by
      rw [hρ,decouple_kron,center_mixed,Matrix.zero_kronecker]
    have h := decouple_bound (F j * (F j)ᴴ - G j * (G j)ᴴ)
    rw [decouple_sub,hz,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (purified_sub ..) (by norm_num))
  refine (Finset.sum_le_sum (fun j _ => hi j)).trans ?_
  simp only [← Finset.mul_sum,add_mul,Finset.sum_add_distrib]
  have h₁ := overlap_sum F (F-G)
  have h₂ := overlap_sum G (F-G)
  rw [hf,Real.sqrt_one,one_mul] at h₁
  rw [hg,Real.sqrt_one,one_mul] at h₂
  linarith

end QuantumSwitch.Accuracy.Erasure
