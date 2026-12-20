import QuantumSwitch.Channels.Entry

/-!
# A reference test with the sharp factor two

An orthogonal reference flag distinguishes the two input vectors. The
two conjugate output entries contribute equally to the trace-norm
witness. This removes any dependence on the input dimension.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Sharp

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private theorem pair_le_one {i j : X} (h : i ≠ j) :
    Matrix.single i i (1:ℂ) + Matrix.single j j 1 ≤ 1 := by
  let P := POVM.coordinate X
  change P.effects i + P.effects j ≤ 1
  rw [← P.sum_eq_one, ← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun x _ _ => nonneg_iff_posSemidef.mpr (P.pos x))

private theorem witness {i j : X} (h : i ≠ j) {z : ℂ} (hz : ‖z‖ = 1) :
    let U := Matrix.single i j z + Matrix.single j i (conj z)
    Uᴴ * U ≤ 1 := by
  have hz₁ : conj z * z = 1 := by rw [Complex.conj_mul', hz]; simp
  have hz₂ : z * conj z = 1 := by rw [mul_comm, hz₁]
  dsimp only
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
    Complex.star_def, starRingEnd_self_apply, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ h,
    Matrix.single_mul_single_of_ne _ _ _ _ h.symm, Matrix.single_mul_single_same,
    hz₁, hz₂, add_zero, zero_add]
  exact pair_le_one h.symm

theorem offdiag {M : CMatrix X} (hm : M.IsHermitian) {i j : X} (h : i ≠ j) :
    2 * ‖M i j‖ ≤ traceNorm M := by
  by_cases he : M i j = 0
  · simpa only [he, norm_zero, mul_zero] using traceNorm_nonneg M
  let z : ℂ := M i j / ‖M i j‖
  have h₀ : ‖M i j‖ ≠ 0 := norm_ne_zero_iff.mpr he
  have h₁ : (‖M i j‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₀
  have hz : ‖z‖ = 1 := by
    rw [show z = _ from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self h₀]
  have heq : M j i = conj (M i j) := (hm.apply j i).symm
  have h₂ : z * M j i = ‖M i j‖ := by
    unfold z
    rw [heq, div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ h₁]
  have h₃ : conj z * M i j = ‖M i j‖ := by
    have hp := congrArg (conj : ℂ → ℂ) h₂
    simpa only [map_mul, heq, starRingEnd_self_apply, Complex.conj_ofReal] using hp
  have ha := traceNorm_variational_contraction_abs_trace_le M _ (witness h hz)
  rw [Matrix.trace_mul_comm, Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul,
    Matrix.trace_single_mul, smul_eq_mul, smul_eq_mul, h₂, h₃] at ha
  simpa [Complex.abs, ← Complex.ofReal_add, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), two_mul] using ha

theorem state_offdiag {ρ σ : QIT.State X} {ε : ℝ}
    (h : ρ.normalizedTraceDistance σ ≤ ε) {i j : X} (he : i ≠ j) :
    ‖ρ.matrix i j - σ.matrix i j‖ ≤ ε := by
  change (1 / 2 : ℝ) * traceNorm (ρ.matrix - σ.matrix) ≤ ε at h
  have hs := offdiag (ρ.pos.isHermitian.sub σ.pos.isHermitian) he
  rw [Matrix.sub_apply] at hs
  linarith

def flag (i j : X) (x : X × Fin 2) : ℂ :=
  if x.1 = (if x.2 = 0 then i else j) then (Real.sqrt 2 : ℂ)⁻¹ else 0

private theorem half :
    (Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← sq,
    ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]

def flagged (i j : X) : QIT.State (X × Fin 2) :=
  (PureVector.mk (flag i j) (by
    rw [Matrix.trace, Fintype.sum_prod_type_right]
    simp only [Matrix.diag_apply, rankOneMatrix_apply, flag, apply_ite star,
      star_zero, ite_mul_ite, half, mul_zero]
    norm_num [Fin.sum_univ_two])).state

theorem flagged_cut (i j : X) :
    Circuit.cut (flagged i j).matrix 0 1 = (2:ℂ)⁻¹ • Matrix.single i j 1 := by
  ext x y
  by_cases hx : x = i
  · subst x
    by_cases hy : y = j
    · subst y
      simp only [Circuit.cut, Matrix.of_apply, flagged, PureVector.state_matrix, rankOneMatrix_apply, flag,
        ite_true, one_ne_zero, ite_false, half, Matrix.smul_apply, Matrix.single_apply_same,
        smul_eq_mul, mul_one]
    · simp [Circuit.cut, flagged, flag, hy, Ne.symm hy]
  · simp [Circuit.cut, flagged, flag, hx, Ne.symm hx]

theorem complete_entry {Φ Ψ : Channel X Y} {ε : ℝ} (h : CompleteBound Φ Ψ ε)
    (i j : X) (u v : Y) :
    ‖Φ.map (Matrix.single i j 1) u v - Ψ.map (Matrix.single i j 1) u v‖ ≤ 2 * ε := by
  have he : (u, (0 : Fin 2)) ≠ (v, (1 : Fin 2)) := by simp
  have e := state_offdiag (h (Fin 2) (flagged i j)) he
  change ‖Circuit.extend (Fin 2) Φ.map (flagged i j).matrix (u,0) (v,1) -
      Circuit.extend (Fin 2) Ψ.map (flagged i j).matrix (u,0) (v,1)‖ ≤ _ at e
  simp only [Circuit.extend_apply, flagged_cut, map_smul, Matrix.smul_apply,
    smul_eq_mul, ← mul_sub, norm_mul, norm_inv] at e
  norm_num at e
  linarith

end QuantumSwitch.Accuracy.Lower.Sharp
