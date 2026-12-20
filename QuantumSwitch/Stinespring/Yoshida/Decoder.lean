import QuantumSwitch.Stinespring.Yoshida.Normalizer

/-!
# A deterministic decoder on the permutation register

The block matrix with (g,h) block U_g F(I)⁻¹ U_h† is positive. Its partial
trace is the transpose of a projection Q on the permutation register. Thus
the associated completely positive map needs only one additional term:
measure I - Q and prepare any fixed state. This defines a trace-preserving
map even when the representation has linearly dependent group elements.
-/

namespace QuantumSwitch.Yoshida

open QIT Matrix
open scoped ComplexOrder

noncomputable section

variable {G H : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  (U : Rep G H)

/-- Vertically stack the representing matrices. -/
def columns : Matrix (G × H) H ℂ := Matrix.of fun p j => op U p.1 p.2 j

def decoderBlock : CMatrix (G × H) := columns U * weight U * (columns U)ᴴ

omit [DecidableEq G] in
theorem decoderBlock_pos : (decoderBlock U).PosSemidef :=
  (weight_pos U).posSemidef.mul_mul_conjTranspose_same _

omit [DecidableEq G] in
theorem decoderBlock_entry (g h : G) (i j : H) :
    decoderBlock U (g,i) (h,j) = (op U g * weight U * (op U h)ᴴ) i j := by
  simp only [decoderBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, columns, Matrix.of_apply]

/-- The successful part of the decoder. -/
def read : MatrixMap G H := MatrixMap.ofChoiMatrix (decoderBlock U)

theorem read_apply (L : CMatrix G) :
    read U L = ∑ g, ∑ h, L g h • (op U g * weight U * (op U h)ᴴ) := by
  ext i j
  simp only [read, MatrixMap.ofChoiMatrix_apply, decoderBlock_entry,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

def effect : CMatrix G :=
  Matrix.of fun g h => ((op U g)ᴴ * (op U h * weight U)).trace

omit [DecidableEq G] in
theorem effect_entry (g h : G) :
    effect U g h = ((op U g)ᴴ * (op U h * weight U)).trace := rfl

theorem trace_read (L : CMatrix G) :
    (read U L).trace = (L * effect U).trace := by
  rw [read_apply]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  change _ = ∑ g, (L * effect U) g g
  simp only [Matrix.mul_apply, effect_entry]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.trace_mul_comm (op U g * weight U)]

omit [DecidableEq G] in
theorem effect_adjoint : (effect U)ᴴ = effect U := by
  ext g h
  rw [Matrix.conjTranspose_apply, effect_entry, effect_entry, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (weight_pos U).isHermitian.eq, Matrix.trace_mul_cycle,
    Matrix.trace_mul_comm (op U h * weight U)]

omit [DecidableEq G] in
theorem effect_squared : effect U * effect U = effect U := by
  ext g h
  have hF : frame U (op U h * weight U) = op U h := by
    rw [frame_left, frame_weight, Matrix.mul_one]
  calc
    _ = ((op U g)ᴴ * (frame U (op U h * weight U) * weight U)).trace := by
      rw [Matrix.mul_apply, frame_apply, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        effect_entry, effect_entry, mul_comm]
    _ = _ := by rw [hF]; rfl

theorem complement_pos : (1 - effect U).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - effect U)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, effect_adjoint, Matrix.sub_mul,
    Matrix.mul_sub (effect U), Matrix.one_mul, Matrix.mul_one, effect_squared, sub_self,
    sub_zero] at h
  exact h

/-- Fallback state for inputs outside the support of a physical record. -/
def completeBlock (σ : State H) : CMatrix (G × H) :=
  decoderBlock U + Matrix.kronecker (1 - effect U)ᵀ σ.matrix

theorem completeBlock_pos (σ : State H) : (completeBlock U σ).PosSemidef :=
  (decoderBlock_pos U).add ((complement_pos U).transpose.kronecker σ.pos)

theorem completeBlock_map (σ : State H) (L : CMatrix G) :
    MatrixMap.ofChoiMatrix (completeBlock U σ) L =
      read U L + (L * (1 - effect U)).trace • σ.matrix := by
  ext i j
  simp only [read, MatrixMap.ofChoiMatrix_apply, completeBlock, Matrix.add_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

theorem completeBlock_tp (σ : State H) :
    MatrixMap.IsTracePreserving (MatrixMap.ofChoiMatrix (completeBlock U σ)) := by
  intro L
  rw [completeBlock_map, Matrix.trace_add, trace_read, Matrix.trace_smul,
    σ.trace_eq_one, smul_eq_mul, mul_one, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  abel

/-- Physical decoder. Its only inputs at design time are a known representation
and an arbitrary fixed fallback state. -/
def decoder (σ : State H) : Channel G H where
  map := MatrixMap.ofChoiMatrix (completeBlock U σ)
  completelyPositive := MatrixMap.ofChoiMatrix_isCompletelyPositive (completeBlock_pos U σ)
  tracePreserving := completeBlock_tp U σ
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (MatrixMap.ofChoiMatrix_isCompletelyPositive (completeBlock_pos U σ))

theorem decoder_map (σ : State H) (L : CMatrix G) :
    (decoder U σ).map L =
      read U L + (L.trace - (read U L).trace) • σ.matrix := by
  change MatrixMap.ofChoiMatrix (completeBlock U σ) L = _
  rw [completeBlock_map, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, trace_read]

end

end QuantumSwitch.Yoshida
