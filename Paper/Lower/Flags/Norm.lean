import Paper.Lower.Flags.Reference
import Accuracy.Lower.Frame.Measurement

/-!
# Operational estimates for an arbitrary bounded observable
-/

namespace QuantumSwitch.Paper.Lower.Flags

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Haar (bvalue)
open scoped ComplexConjugate

noncomputable section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype R] [DecidableEq R]

theorem scale_down (K : CMatrix Y) :
    ∃ L : CMatrix Y, Lᴴ * L ≤ 1 ∧ K = (‖K‖ : ℂ) • L := by
  let L := ((‖K‖⁻¹ : ℝ) : ℂ) • K
  have hl : ‖L‖ ≤ 1 := by
    by_cases hk : K = 0
    · simp [L,hk]
    have hp : ‖K‖ ≠ 0 := norm_ne_zero_iff.mpr hk
    unfold L
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),inv_mul_cancel₀ hp]
  refine ⟨L,((Bound.of_norm _).mono ?_).le_one,?_⟩
  · nlinarith only [hl,norm_nonneg L,mul_nonneg (sub_nonneg.mpr hl) (norm_nonneg L)]
  · by_cases hk : K = 0
    · simp [hk]
    have hp : (‖K‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hk
    simp only [L,Complex.ofReal_inv,smul_smul,mul_inv_cancel₀ hp,one_smul]

omit [DecidableEq R] in
theorem expect_scale (M : MatrixMap X Y) (z : R × X → ℂ) (a : ℝ) (K : CMatrix (R × Y)) :
    expect M z ((a : ℂ) • K) = a * expect M z K := by
  rw [expect,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  rfl

theorem expect_unit (Φ : Channel X Y) {z : R × X → ℂ} (hz : weight z = 1)
    {K : CMatrix (R × Y)} (hk : Kᴴ*K ≤ 1) :
    |expect Φ.map z K| ≤ 1 := by
  let σ := (Φ.prod (Channel.idChannel R)).applyState (input z hz).state
  rw [expect,withRef_eq Φ.map hz,submatrix_trace]
  refine (Complex.abs_re_le_norm _).trans ?_
  exact (traceNorm_variational_contraction_abs_trace_le σ.matrix _
    (submatrix_contraction (Equiv.prodComm R Y).symm K hk)).trans (DME.traceNorm_state σ).le

theorem expect_norm (Φ : Channel X Y) {z : R × X → ℂ} (hz : weight z = 1)
    (K : CMatrix (R × Y)) : |expect Φ.map z K| ≤ ‖K‖ := by
  obtain ⟨L,hl,he⟩ := scale_down K
  conv_lhs => rw [he,expect_scale,abs_mul,abs_of_nonneg (norm_nonneg _)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (expect_unit Φ hz hl) (norm_nonneg K)

theorem expect_difference {Φ Ψ : Channel X Y} {ε : ℝ}
    (h : CompleteBound Φ Ψ ε) {z : R × X → ℂ} (hz : weight z = 1)
    (K : CMatrix (R × Y)) :
    |expect Φ.map z K - expect Ψ.map z K| ≤ 2*ε * ‖K‖ := by
  obtain ⟨L,hl,he⟩ := scale_down K
  conv_lhs => rw [he,expect_scale,expect_scale,← mul_sub,abs_mul,abs_of_nonneg (norm_nonneg _)]
  rw [mul_comm (2*ε)]
  exact mul_le_mul_of_nonneg_left (expect_close h hz hl) (norm_nonneg K)

omit [DecidableEq R] in
theorem expect_mixture {P A B : Channel X Y} {a : ℝ} (h : Mixture a P A B)
    (z : R × X → ℂ) (K : CMatrix (R × Y)) :
    expect P.map z K = a * expect A.map z K + (1-a) * expect B.map z K := by
  have he : withRef P.map z =
      (a : ℂ) • withRef A.map z + ((1-a : ℝ) : ℂ) • withRef B.map z := by
    ext i j
    simp only [withRef,Matrix.of_apply,h _,Matrix.smul_apply,Matrix.add_apply]
  simp only [expect,he,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,
    smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul]

end

end QuantumSwitch.Paper.Lower.Flags
