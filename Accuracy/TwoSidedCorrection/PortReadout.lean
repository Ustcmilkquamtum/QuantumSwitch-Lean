import Accuracy.TwoSidedCorrection.PortAmplitude

/-!
# The readout resource from the selected size

Both the sender and the unused resource are normalized. The same
Hermitian correction is used in the isometric readout and in the
moment bounds for the later programs.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Finset Auxiliary Tracial
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n : ℕ}
  {w z : YoungDiagram → ℝ} {δ : ℝ}

omit [Fintype T] [Nonempty T] in
theorem encoding_scale (a : ℂ) (Z : Matrix (Words n T) (Words n T) ℂ) :
    encoding (a • Z) = a • encoding Z := by
  ext p x
  by_cases h : x = p.2 p.1.1 <;> simp [encoding, h, mul_left_comm]

theorem normalize_distance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X Y : E} (hx : 1/2 ≤ ‖X‖) (hy : 0 < ‖Y‖) :
    ‖(‖X‖ : ℂ)⁻¹ • X - (‖Y‖ : ℂ)⁻¹ • Y‖ ≤ 4 * ‖X - Y‖ := by
  have hp : 0 < ‖X‖ := by linarith
  have h₀ : (‖X‖ : ℂ)⁻¹ - (‖Y‖ : ℂ)⁻¹ =
      (‖X‖ : ℂ)⁻¹ * (((‖Y‖ - ‖X‖ : ℝ) : ℂ)) * (‖Y‖ : ℂ)⁻¹ := by
    have ha := Complex.ofReal_ne_zero.mpr hp.ne'
    have hb := Complex.ofReal_ne_zero.mpr hy.ne'
    rw [Complex.ofReal_sub]
    field_simp
  have he : ‖(‖X‖ : ℂ)⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (beta_inv hx).2
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((‖X‖ : ℂ)⁻¹ • Y) _).trans ?_
  rw [← smul_sub, ← sub_smul, norm_smul, norm_smul, h₀, norm_mul, norm_mul, mul_assoc,
    norm_inv (‖Y‖ : ℂ), Complex.norm_real ‖Y‖, Real.norm_eq_abs ‖Y‖, abs_of_nonneg hy.le,
    inv_mul_cancel₀ hy.ne', mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hm := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le X Y)
    (norm_nonneg (‖X‖ : ℂ)⁻¹)
  linarith [mul_le_mul_of_nonneg_right he (norm_nonneg (X-Y))]

theorem Chosen.moments (h : Chosen (Fintype.card T) n w z δ)
    (hb : 1/2 ≤ beta (Fintype.card T) n w z) :
    let b := beta (Fintype.card T) n w z
    ResourceMoments (state T (n+1) w) (block (correctedOp T n w z))
      (hMoment (Fintype.card T) n w z b) (fourthMoment (Fintype.card T) n w z b) := by
  intro b
  have hp : 0 < b := by dsimp [b]; linarith
  let f := deviation (Fintype.card T) w z b
  let r := b⁻¹ * 1 - 1
  let A := functionOf T n w f r
  have ha : Aᴴ = A := h.family.system.extended_adj f r
  refine ⟨?_, ?_, function_covariant f r, ?_, hMoment_nonneg, fourthMoment_nonneg, ?_, ?_⟩
  · rw [state_norm h.family, h.normalized, Complex.ofReal_one]
  · change ‖A‖ ≤ 4
    apply h.family.system.extended_norm (fun p _ => h.deviation_bound hb p)
    obtain ⟨h₁,h₂⟩ := beta_inv hb
    unfold r b
    rw [abs_le]
    constructor <;> linarith
  · apply block_moments (posSemidef_self_mul_conjTranspose _) ha
      (h.family.function_commutes f r)
    change meanBlocks _ (block (extended _ _ f r ^ 4)) = _
    rw [h.family.system.extended_pow]
    exact h.family.mean _ _
  · change meanBlocks _ (block (functionOf T n w f r)) = _
    rw [h.family.mean, show law _ _ _ f = _ from mean_deviation (h.law_one Fintype.card_pos) hp,
      Complex.ofReal_neg]
  · have he : square (block A) = block (A ^ 2) := by
      rw [pow_two, ← show flatten (square (block A)) = A * A from flatten_square _]
      rfl
    change meanBlocks _ (square (block A)) = _
    rw [he]
    unfold A functionOf
    rw [h.family.system.extended_pow]
    have ht := h.family.mean (fun p => f p ^ 2) (r ^ 2)
    unfold f at ht
    rw [← hMoment_twice, Complex.ofReal_mul, Complex.ofReal_ofNat] at ht
    exact ht

structure Readout (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (t C : ℝ) where
  χ : Matrix (Words (n+1) T) (Words (n+1) T) ℂ
  η : Matrix (Words n T) (Words n T) ℂ
  F : Matrix (Label n T) (T × Words (n+1) T) ℂ
  H : Matrix (T × Words (n+1) T) (T × Words (n+1) T) ℂ
  h : ℝ
  μ : ℝ
  normalized : (η * ηᴴ).trace = 1
  isometry : Fᴴ * F = 1
  moments : ResourceMoments χ (block H) h μ
  rate : MomentRate h μ t (8192 * C ^ 2)
  close : ‖applyTo χ (F * (1 + H)) - encoding η‖ ≤ 8 * C ^ 3 * t ^ 3

end

end QuantumSwitch.Accuracy.TwoSided.Ports
