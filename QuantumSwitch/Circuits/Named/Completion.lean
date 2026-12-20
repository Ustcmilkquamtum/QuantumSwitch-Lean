import QuantumSwitch.Circuits.Named.Ready
import QuantumSwitch.Channels.Code

/-!
# Completing an instrument defined on an effective input space

The isometry V identifies the effective input with a subspace of the full
wire. An arbitrary selected outcome receives a fixed state on the orthogonal
complement. The completed instrument agrees on the code even with an
arbitrary reference. This is the instrument extension in S2.1.
-/

open QIT Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Instrument

open Code Circuit

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X B : Register} {Y : ι → Register}

private theorem cp_add {C D : Register} {L K : MatrixMap C D}
    (hL : MatrixMap.IsCompletelyPositive L) (hK : MatrixMap.IsCompletelyPositive K) :
    MatrixMap.IsCompletelyPositive (L + K) := by
  have e : MatrixMap.choi (L + K) = MatrixMap.choi L + MatrixMap.choi K := by
    ext
    rfl
  rw [MatrixMap.IsCompletelyPositive, e]
  exact Matrix.PosSemidef.add hL hK

def redirect (B : Register) (i : ι) (σ : State (Y i)) : Instrument B Y where
  op j := if h : i = j then h ▸ (Channel.replacer (a := B) σ).map else 0
  cp j := by
    by_cases h : i = j
    · subst j
      rw [dite_eq_left rfl]
      exact (Channel.replacer (a := B) σ).completelyPositive
    · rw [dite_eq_right h]
      exact Named.cp_zero B (Y j)
  total := by
    intro ρ
    rw [Finset.sum_eq_single i]
    · rw [dite_eq_left rfl]
      exact (Channel.replacer (a := B) σ).tracePreserving ρ
    · intro j _ h
      simp [Ne.symm h]
    · simp

variable (M : Instrument X Y) (V : ReferenceIsometry X B) (i : ι) (σ : State (Y i))

def complete : Instrument B Y where
  op := fun j => (M.op j).comp (compress V) +
    ((redirect (Y := Y) B i σ).op j).comp (outside V)
  cp := fun j => cp_add (C := B) (D := Y j)
    (MatrixMap.isCompletelyPositive_comp _ _ (M.cp j) (compress_cp V))
    (MatrixMap.isCompletelyPositive_comp _ _ ((redirect (Y := Y) B i σ).cp j) (outside_cp V))
  total := by
    intro ρ
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Matrix.trace_add,
      Finset.sum_add_distrib]
    rw [M.total, (redirect (Y := Y) B i σ).total, Code.total]

theorem complete_selected (ρ : CMatrix B) :
    (M.complete V i σ).op i ρ =
      M.op i (V.matrixᴴ * ρ * V.matrix) + (perp V * ρ).trace • σ.matrix := by
  change M.op i (compress V ρ) + (redirect (Y := Y) B i σ).op i (outside V ρ) = _
  have he : (redirect (Y := Y) B i σ).op i = (Channel.replacer (a := B) σ).map := by
    simp [redirect]
  rw [he, Channel.replacer_map, compress_apply, outside_apply, Matrix.trace_mul_cycle, perp_idem]

theorem complete_other {j : ι} (h : i ≠ j) (ρ : CMatrix B) :
    (M.complete V i σ).op j ρ = M.op j (V.matrixᴴ * ρ * V.matrix) := by
  change M.op j (compress V ρ) + (redirect (Y := Y) B i σ).op j (outside V ρ) = _
  have he : (redirect (Y := Y) B i σ).op j = 0 := by simp [redirect,h]
  simp [he]

theorem complete_encode (j : ι) :
    ((M.complete V i σ).op j).comp (encode V).map = M.op j := by
  apply LinearMap.ext
  intro ρ
  change M.op j (compress V ((encode V).map ρ)) +
    (redirect (Y := Y) B i σ).op j (outside V ((encode V).map ρ)) = M.op j ρ
  rw [compress_apply, outside_apply, encode_apply, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, V.isometry, Matrix.one_mul, Matrix.mul_assoc,
    V.isometry, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, perp_mul]
  simp

theorem complete_reference (j : ι) (R : Register) :
    (extend R ((M.complete V i σ).op j)).comp (extend R (encode V).map) =
      extend R (M.op j) := by
  rw [← extend_comp, complete_encode]

end QuantumSwitch.Instrument
