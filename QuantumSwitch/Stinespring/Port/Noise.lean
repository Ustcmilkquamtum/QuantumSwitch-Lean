import QuantumSwitch.Stinespring.Port.Isotropic
import QIT.Core.Map.ChoiCharacterization

/-!
# The complementary normalized projector is a channel state

For d ≥ 2 the complement of the Bell projector has rank d²-1. Dividing
by that rank gives input marginal I/d. We construct the associated
trace-preserving channel explicitly.
-/

namespace QuantumSwitch.Port

open QIT Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]

theorem bell_adjoint : (bell T)ᴴ = bell T :=
  (State.maximallyEntangled (Equiv.refl T)).pos.isHermitian

theorem bell_square : bell T * bell T = bell T :=
  (PureVector.maximallyEntangled (Equiv.refl T)).state_matrix_mul_self

theorem bell_trace : (bell T).trace = 1 :=
  (State.maximallyEntangled (Equiv.refl T)).trace_eq_one

theorem complement_adjoint : (1 - bell T)ᴴ = 1 - bell T := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, bell_adjoint]

theorem complement_square : (1 - bell T) * (1 - bell T) = 1 - bell T := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, bell_square, sub_self,
    sub_zero]

theorem complement_pos : (1 - bell T).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (1 - bell T)
  rw [complement_adjoint, complement_square] at h
  exact h

theorem identityChoi_eq : identityChoi T = (Fintype.card T : ℂ) • bell T := by
  have hd : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [identityChoi, bell_entry, mul_ite, hd]

omit [Nonempty T] in
theorem partial_identity :
    partialTraceB (1 : CMatrix (T × T)) = (Fintype.card T : ℂ) • (1 : CMatrix T) := by
  ext x y
  by_cases h : x = y <;> simp [partialTraceB, Matrix.one_apply, h]

theorem partial_bell :
    partialTraceB (bell T) = (Fintype.card T : ℂ)⁻¹ • (1 : CMatrix T) := by
  have he := (MatrixMap.isTracePreserving_iff_partialTraceB_choi _).mp
    (Channel.idChannel T).tracePreserving
  rw [id_choi, identityChoi_eq] at he
  have hd : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change MatrixMap.partialTraceB T T ((Fintype.card T : ℂ) • bell T) = 1 at he
  rw [map_smul] at he
  change MatrixMap.partialTraceB T T (bell T) = _
  rw [← he, inv_smul_smul₀ hd]

def noiseState : CMatrix (T × T) :=
  ((Fintype.card T : ℂ) ^ 2 - 1)⁻¹ • (1 - bell T)

variable {T}

omit [Nonempty T] [DecidableEq T] in
theorem denom_ne (hd : 2 ≤ Fintype.card T) : (Fintype.card T : ℂ) ^ 2 - 1 ≠ 0 := by
  have h : 1 < Fintype.card T ^ 2 := by nlinarith
  exact sub_ne_zero.mpr (by exact_mod_cast h.ne')

theorem noise_marginal (hd : 2 ≤ Fintype.card T) :
    partialTraceB (noiseState T) = (Fintype.card T : ℂ)⁻¹ • (1 : CMatrix T) := by
  have hd' : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change MatrixMap.partialTraceB T T (noiseState T) = _
  rw [noiseState, map_smul, map_sub]
  change _ • (partialTraceB (1 : CMatrix (T × T)) - partialTraceB (bell T)) = _
  rw [partial_identity, partial_bell, ← sub_smul, smul_smul]
  congr 1
  field_simp [denom_ne hd]

theorem noise_pos (hd : 2 ≤ Fintype.card T) : (noiseState T).PosSemidef := by
  apply (complement_pos T).smul
  have h : 1 ≤ Fintype.card T ^ 2 := by nlinarith
  exact inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast h))

def noise (hd : 2 ≤ Fintype.card T) : Channel T T where
  map := MatrixMap.ofChoiMatrix ((Fintype.card T : ℂ) • noiseState T)
  completelyPositive := MatrixMap.ofChoiMatrix_isCompletelyPositive
    ((noise_pos hd).smul (by positivity : (0 : ℂ) ≤ Fintype.card T))
  tracePreserving := by
    rw [MatrixMap.isTracePreserving_iff_partialTraceB_choi, MatrixMap.choi_ofChoiMatrix]
    change MatrixMap.partialTraceB T T ((Fintype.card T : ℂ) • noiseState T) = _
    rw [map_smul]
    change (Fintype.card T : ℂ) • partialTraceB (noiseState T) = _
    rw [noise_marginal hd, smul_inv_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (MatrixMap.ofChoiMatrix_isCompletelyPositive
      ((noise_pos hd).smul (by positivity : (0 : ℂ) ≤ Fintype.card T)))

theorem noise_choi (hd : 2 ≤ Fintype.card T) :
    MatrixMap.choi (noise hd).map = (Fintype.card T : ℂ) • noiseState T :=
  MatrixMap.choi_ofChoiMatrix _

end

end QuantumSwitch.Port
