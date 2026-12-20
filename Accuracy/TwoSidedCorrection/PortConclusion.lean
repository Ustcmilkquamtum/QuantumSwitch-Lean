import Accuracy.TwoSidedCorrection.PortReadout

/-!
# From scalar size selection to the resources in (82) and (83)
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Auxiliary Tracial
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n : ℕ}
  {w z : YoungDiagram → ℝ} {δ : ℝ}

theorem normalized_receiver (h : Family (Fintype.card T) n z)
    (hp : 0 < ‖encoding (state T n z)‖) :
    let η := (‖encoding (state T n z)‖ : ℂ)⁻¹ • state T n z
    (η * ηᴴ).trace = 1 := by
  intro η
  unfold η
  have hc := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    state_norm h, ← encoding_norm_sq h]
  simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, smul_eq_mul, Complex.ofReal_pow]
  field_simp

theorem Chosen.explicit_readout (h : Chosen (Fintype.card T) n w z δ)
    (hsmall : δ ≤ 1/4) {C t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hc : 1 ≤ C) (he : δ = C * t) :
    ∃ p : Readout T n t C, p.χ = state T (n+1) w ∧ p.H = correctedOp T n w z ∧
      p.μ = fourthMoment (Fintype.card T) n w z (beta (Fintype.card T) n w z) := by
  obtain ⟨F,hf,hp⟩ := polar h.family h.count z
  have hδ : 0 < δ := by rw [he]; exact mul_pos (by linarith) ht
  let b := beta (Fintype.card T) n w z
  let X := applyTo (state T (n+1) w) (F * cappedOp T n w z)
  let Z := encoding (state T n z)
  have hx : ‖X‖ = b := h.capped_norm hf
  have hb : 1/2 ≤ b := by linarith [(abs_le.mp (h.beta_close hδ)).1]
  have hz : ‖X-Z‖ ≤ 2 * δ ^ 3 := h.capped_error hδ hf hp
  have hpos : 0 < ‖Z‖ := by
    have ha : δ ^ 3 ≤ (1/4 : ℝ) ^ 3 := pow_le_pow_left₀ hδ.le hsmall _
    linarith [norm_sub_norm_le X Z]
  let η := (‖Z‖ : ℂ)⁻¹ • state T n z
  refine ⟨⟨state T (n+1) w, η, F, correctedOp T n w z,
    hMoment (Fintype.card T) n w z b, fourthMoment (Fintype.card T) n w z b,
    normalized_receiver h.shorter hpos, hf, h.moments hb,
    h.rate Fintype.card_pos hb (h.beta_close hδ) ht ht' hc he, ?_⟩,rfl,rfl,rfl⟩
  unfold η
  rw [corrected_eq, Matrix.mul_smul, applyTo_scale, encoding_scale]
  have hxy := normalize_distance (X := X) (by rw [hx]; exact hb) hpos
  rw [hx] at hxy
  refine hxy.trans ?_
  exact (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 4)).trans
    (le_of_eq (by rw [he]; ring))

theorem Chosen.readout (h : Chosen (Fintype.card T) n w z δ)
    (hsmall : δ ≤ 1/4) {C t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hc : 1 ≤ C) (he : δ = C * t) :
    Nonempty (Readout T n t C) := by
  obtain ⟨p,_⟩ := h.explicit_readout hsmall ht ht' hc he
  exact ⟨p⟩

end

end QuantumSwitch.Accuracy.TwoSided.Ports
