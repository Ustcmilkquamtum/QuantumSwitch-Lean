import QuantumSwitch.Stinespring.Yoshida.Decoder
import QuantumSwitch.Channels.Control

/-!
# Recovering the normalized group-algebra projection from a coherent record

A coherent, uniformly controlled family of inverse representations is
followed by discarding the represented system. The record alone is
sufficient to implement X ↦ F(X) F(I)⁻¹. The fallback outcome of the
decoder has zero weight on every such record.
-/

namespace QuantumSwitch.Yoshida

open QIT Matrix Wires

noncomputable section

variable {G H : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  (U : Rep G H)

def inverseIso (g : G) : ReferenceIsometry H H :=
  ⟨(op U g)ᴴ, by rw [Matrix.conjTranspose_conjTranspose, op_mul_adjoint]⟩

def record : Channel H G := (coherentIso (inverseIso U)).outputChannel

theorem record_entry (X : CMatrix H) (g h : G) :
    (record U).map X g h =
      (Fintype.card G : ℂ)⁻¹ * (op U h * (op U g)ᴴ * X).trace := by
  rw [record, coherent_output]
  change (Fintype.card G : ℂ)⁻¹ *
    ((op U g)ᴴ * X * ((op U h)ᴴ)ᴴ).trace = _
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_cycle]

theorem read_record_column (X : CMatrix H) (h : G) :
    (∑ g, (record U).map X g h • (op U g * weight U * (op U h)ᴴ)) =
      (Fintype.card G : ℂ)⁻¹ • (frame U X * weight U) := by
  rw [frame_apply, Matrix.sum_mul, Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  rw [show (Equiv.mulRight h) g = g*h from rfl, record_entry, op_mul,
    Matrix.conjTranspose_mul, ← Matrix.mul_assoc (op U h), op_mul_adjoint, Matrix.one_mul,
    Matrix.mul_assoc (op U g) (op U h), ← weight_comm, ← Matrix.mul_assoc (op U g),
    Matrix.mul_assoc (op U g * weight U), op_mul_adjoint, Matrix.mul_one,
    Matrix.smul_mul, smul_smul]

theorem read_record (X : CMatrix H) :
    read U ((record U).map X) = frame U X * weight U := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [read_apply, Finset.sum_comm]
  simp_rw [read_record_column]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

theorem decoder_record (σ : State H) (X : CMatrix H) :
    (decoder U σ).map ((record U).map X) = frame U X * weight U := by
  rw [decoder_map, (record U).tracePreserving, read_record, normalized_trace,
    sub_self, zero_smul, add_zero]

/-- Characterization sufficient for identifying the reconstruction with
a Haar twirl. The image lies in the group algebra and all expectations
against the adjoint permutation matrices agree with the input. -/
theorem decoder_record_eq (σ : State H) (X Y : CMatrix H)
    (hY : Y ∈ algebra U)
    (ht : ∀ g : G, ((op U g)ᴴ * Y).trace = ((op U g)ᴴ * X).trace) :
    (decoder U σ).map ((record U).map X) = Y := by
  have hm : frame U Y = frame U X := by
    rw [frame_apply, frame_apply]
    simp_rw [ht]
  rw [decoder_record, ← hm, frame_on_algebra U hY, Matrix.mul_assoc, center_weight,
    Matrix.mul_one]

end

end QuantumSwitch.Yoshida
