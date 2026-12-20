import QuantumSwitch.Gaussian.Fourth

/-!
# Quantitative loss in the polar comparison

The polynomial inequality follows by taking the trace of
`(H - s I) (H² + 2s H) (H - s I)` for a positive matrix H.
-/

open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Gaussian

variable {E K : Type} [Fintype E] [Fintype K] [DecidableEq K]

theorem quartic_nonneg {H : Matrix K K ℂ} (hh : H.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ ((H * H) * (H * H)).trace.re - 3*s^2*(H*H).trace.re + 2*s^3*H.trace.re := by
  have he : Hᴴ = H := hh.isHermitian
  have h₂ := posSemidef_conjTranspose_mul_self H
  rw [he] at h₂
  have h := ((h₂.add (hh.smul (add_nonneg hs hs))).conjTranspose_mul_mul_same
    (H - s • (1 : Matrix K K ℂ))).trace_nonneg.1
  simp only [conjTranspose_sub,he,conjTranspose_smul,star_trivial,conjTranspose_one,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,
    trace_sub,trace_add,trace_smul,Complex.sub_re,Complex.add_re,Complex.smul_re,
    smul_eq_mul,Complex.zero_re] at h
  rw [Matrix.mul_assoc]
  linarith

theorem loss_nonneg (x : E × K → ℂ) :
    0 ≤ (raw4 x).re - 3*Fintype.card E*lengthSq x +
      2*Fintype.card E*Real.sqrt (Fintype.card E)*radialTrace x := by
  have h := quartic_nonneg (radiusMat_nonneg x).posSemidef (Real.sqrt_nonneg (Fintype.card E))
  rw [show Real.sqrt (Fintype.card E)^3 = Fintype.card E * Real.sqrt (Fintype.card E) by
    rw [pow_succ,Real.sq_sqrt (by positivity)],Real.sq_sqrt (by positivity),radiusMat_sq,
    ← lengthSq_entries,entries_array,Complex.ofReal_re,← mul_assoc] at h
  exact h

theorem loss_mean (E K : Type) [Fintype E] [Fintype K] [DecidableEq K] :
    0 ≤ ((Fintype.card E:ℝ)^2 * Fintype.card K + Fintype.card E * (Fintype.card K:ℝ)^2) -
      3*Fintype.card E*((Fintype.card E:ℝ)*Fintype.card K) +
      2*Fintype.card E*Real.sqrt (Fintype.card E)*
        (∫ x, radialTrace x ∂standard (E × K)) := by
  have h : 0 ≤ ∫ x, (raw4 x).re - 3*Fintype.card E*lengthSq x +
      2*Fintype.card E*Real.sqrt (Fintype.card E)*radialTrace x ∂standard (E × K) :=
    integral_nonneg fun x => loss_nonneg x
  have h₁ := raw4_integrable E K
  have h₂ := (lengthSq_integrable (E × K)).const_mul (3*(Fintype.card E:ℝ))
  have h₃ := (radialTrace_integrable E K).const_mul (2*Fintype.card E*Real.sqrt (Fintype.card E))
  have h₄ : Integrable (fun x => (raw4 x).re) (standard (E × K)) := h₁.re
  have h₅ : Integrable (fun x => (raw4 x).re - 3*Fintype.card E*lengthSq x)
      (standard (E × K)) := h₄.sub h₂
  rw [integral_add h₅ h₃,integral_sub h₄ h₂] at h
  have hx : (∫ x, (raw4 x).re ∂standard (E × K)) = (∫ x, raw4 x ∂standard (E × K)).re :=
    integral_re h₁
  rw [hx,mean_raw4,
    integral_const_mul,integral_const_mul,mean_lengthSq,Fintype.card_prod,Nat.cast_mul] at h
  simpa [pow_two] using h

theorem polar_mean (E K : Type) [Fintype E] [Nonempty E] [Fintype K] [DecidableEq K]
    [Nonempty K] :
    ∃ α : ℝ, 0 ≤ α ∧ 1-α ≤ Fintype.card K / (2*(Fintype.card E:ℝ)) ∧
      meanRadius E K = ((Real.sqrt (Fintype.card E) * α : ℝ) : ℂ) • (1 : Matrix K K ℂ) := by
  obtain ⟨a,ha,he,ht⟩ := meanRadius_scalar E K
  have hE : 0 < (Fintype.card E : ℝ) := by positivity
  have hK : 0 < (Fintype.card K : ℝ) := by positivity
  have hs := Real.sqrt_pos.mpr hE
  have h := loss_mean E K
  rw [ht] at h
  refine ⟨a/Real.sqrt (Fintype.card E),by positivity,?_,by rw [mul_div_cancel₀ _ hs.ne',he]⟩
  have hh : 2*(Fintype.card E:ℝ) - 2 * Real.sqrt (Fintype.card E) * a ≤ Fintype.card K := by
    apply le_of_mul_le_mul_left _ (mul_pos hE hK)
    linarith
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hh
  have he' : a / Real.sqrt (Fintype.card E) * (Fintype.card E:ℝ) =
      Real.sqrt (Fintype.card E) * a := by
    field_simp
    nlinarith [congrArg (fun x : ℝ => x*a) (Real.sq_sqrt hE.le)]
  linarith

end QuantumSwitch.Gaussian
