import QuantumSwitch.Channels.CodeSwitch
import QuantumSwitch.Stinespring.ProgramProduct

/-!
# Removing an auxiliary identity factor from the complete switch

An auxiliary state is appended to the target and discarded after the
switch. The two orders act identically on that register, including in
both interference blocks.
-/

namespace QuantumSwitch.Learning

open QIT Matrix Wires
open scoped Kronecker

noncomputable section

variable {T H : Type} [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H]

omit [DecidableEq T] in
theorem ordered_keep (K L : CMatrix T) (c : Fin 2) :
    orderedOp (keep H K) (keep H L) c = keep H (orderedOp K L c) := by
  by_cases hc : c = 0 <;>
    simp [orderedOp, hc, keep, ← Matrix.mul_kronecker_mul]

variable (σ : State H)

theorem ordered_tensor (K L : CMatrix T) (X : CMatrix T) (c d : Fin 2) :
    orderedOp (keep H K) (keep H L) c * (Program.append T σ).map X *
      (orderedOp (keep H K) (keep H L) d)ᴴ =
        (Program.append T σ).map (orderedOp K L c * X * (orderedOp K L d)ᴴ) := by
  rw [ordered_keep, ordered_keep]
  simp only [keep, Program.append_map, Matrix.kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

def addTarget (T : Type) [Fintype T] [DecidableEq T] (σ : State H) :
    Channel (Fin 2 × T) (Fin 2 × (T × H)) :=
  (Channel.idChannel (Fin 2)).prod (Program.append T σ)

def dropTarget (T H : Type) [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H] :
    Channel (Fin 2 × (T × H)) (Fin 2 × T) :=
  (Channel.idChannel (Fin 2)).prod (Channel.traceOutRight T H)

private theorem qSwitch_as_sum {I J : Type} [Fintype I] [Fintype J]
    {A B : Channel T T} {K : I → CMatrix T} {L : J → CMatrix T}
    (hA : A.map = MatrixMap.ofKraus K) (hB : B.map = MatrixMap.ofKraus L) :
    (qSwitch A B).map = switchMap K L := qSwitch_map_eq_ofKraus A B hA hB

theorem map_tensor {I J : Type} [Fintype I] [Fintype J]
    (K : I → CMatrix T) (L : J → CMatrix T) (X : CMatrix (Fin 2 × T)) :
    switchMap (fun i => keep H (K i)) (fun j => keep H (L j)) ((addTarget T σ).map X) =
      (addTarget T σ).map (switchMap K L X) := by
  rw [addTarget]
  apply Code.control_ext
  intro c d
  rw [switchMap_block, Code.on_target, Code.on_target, switchMap_block]
  simp only [map_sum, ordered_tensor]

set_option maxHeartbeats 650000 in
theorem tensor_switch (A B : Channel T T) (X : CMatrix (Fin 2 × T)) :
    (qSwitch (A.prod (Channel.idChannel H)) (B.prod (Channel.idChannel H))).map
        ((addTarget T σ).map X) = (addTarget T σ).map ((qSwitch A B).map X) := by
  rw [qSwitch_as_sum A.map_eq_ofKraus B.map_eq_ofKraus,
    qSwitch_as_sum (prod_id_ofKraus H A A.map_eq_ofKraus)
      (prod_id_ofKraus H B B.map_eq_ofKraus)]
  exact map_tensor σ A.kraus B.kraus X

theorem recover_switch (A B : Channel T T) :
    (dropTarget T H).comp
      ((qSwitch (A.prod (Channel.idChannel H)) (B.prod (Channel.idChannel H))).comp
        (addTarget T σ)) = qSwitch A B := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [Wires.comp_map, Wires.comp_map, tensor_switch, dropTarget, addTarget]
  apply Code.control_ext
  intro c d
  rw [Code.on_target, Code.on_target, Program.append_map]
  change partialTraceB (Matrix.kronecker _ σ.matrix) = _
  rw [partialTraceB_kronecker, σ.trace_eq_one, matrixScale_one]

end

end QuantumSwitch.Learning
