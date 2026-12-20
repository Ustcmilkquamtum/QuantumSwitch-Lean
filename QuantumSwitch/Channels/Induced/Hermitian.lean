import QuantumSwitch.Channels.Diamond
import QuantumSwitch.Circuits.Memory

/-! # Extending a trace-norm bound from states to Hermitian inputs -/

open QIT Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Induced

open Circuit

variable {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype R] [DecidableEq R] {ε : ℝ}

theorem on_positive {L : MatrixMap X Y}
    (h : ∀ ρ : State X, traceNorm (L ρ.matrix) ≤ ε)
    {M : CMatrix X} (hm : M.PosSemidef) :
    traceNorm (L M) ≤ ε * M.trace.re := by
  by_cases hzero : M = 0
  · simp [hzero]
  have ht := State.posSemidef_trace_pos_of_ne_zero hm hzero
  let ρ := State.normalizePSD M hm ht.ne'
  have he : (M.trace.re : ℂ) • ρ.matrix = M := by
    rw [Complex.coe_smul]
    exact smul_inv_smul₀ ht.ne' M
  have he' : L M = (M.trace.re : ℂ) • L ρ.matrix := by rw [← map_smul,he]
  rw [he',traceNorm_real_smul_eq ht.le,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h ρ) ht.le

theorem on_hermitian {L : MatrixMap X Y}
    (h : ∀ ρ : State X, traceNorm (L ρ.matrix) ≤ ε)
    {M : CMatrix X} (hm : M.IsHermitian) :
    traceNorm (L M) ≤ ε * traceNorm M := by
  have hsum : traceNorm M = (M⁺).trace.re + (M⁻).trace.re := by
    change (CFC.abs M).trace.re = _
    rw [← CFC.posPart_add_negPart M hm.isSelfAdjoint,Matrix.trace_add,Complex.add_re]
  have he : L M = L M⁺ - L M⁻ := by
    rw [← map_sub,CFC.posPart_sub_negPart M hm.isSelfAdjoint]
  rw [he,hsum,mul_add,sub_eq_add_neg]
  apply (traceNorm_add_le _ _).trans
  rw [traceNorm_neg]
  exact add_le_add (on_positive h (posPart_posSemidef M)) (on_positive h (negPart_posSemidef M))

theorem amplified_states {Φ Ψ : Channel X Y} (h : CompleteBound Φ Ψ ε)
    (ρ : State (X × R)) :
    traceNorm (extend R (Φ.map - Ψ.map) ρ.matrix) ≤ 2 * ε := by
  have hh := h R ρ
  rw [Channel.ancillaChannelTraceDistance_eq_channelDifferenceAction] at hh
  change (1/2 : ℝ) * traceNorm (extend R (Φ.map - Ψ.map) ρ.matrix) ≤ ε at hh
  linarith

theorem channel_adjoint (Φ : Channel X Y) (M : CMatrix X) :
    Φ.map Mᴴ = (Φ.map M)ᴴ := by
  obtain ⟨K,hK⟩ := MatrixMap.exists_kraus_of_choi_psd Φ.map Φ.completelyPositive
  rw [hK]
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,Matrix.conjTranspose_sum,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem diff_adjoint (Φ Ψ : Channel X Y) (M : CMatrix X) :
    (Φ.map - Ψ.map) Mᴴ = ((Φ.map - Ψ.map) M)ᴴ := by
  rw [LinearMap.sub_apply,LinearMap.sub_apply,channel_adjoint,channel_adjoint,Matrix.conjTranspose_sub]

end QuantumSwitch.Induced
