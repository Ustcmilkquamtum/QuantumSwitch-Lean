import QuantumSwitch.Channels.Code
import QuantumSwitch.Channels.Wires

/-!
# Restriction of the switched channel to an isometric code

All four control blocks are checked simultaneously. The Kraus labels
occurring on the two sides of an off-diagonal block agree. Extending
the identity channel to the larger space is allowed to dephase across
the code boundary.
-/

open QIT Matrix
noncomputable section
namespace QuantumSwitch.Code

variable {a b I J : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable (V : ReferenceIsometry a b)

/-- The extra label is the orthogonal-complement branch. -/
def padded (K : I → CMatrix a) : Option I → CMatrix b
  | none => perp V
  | some i => V.matrix * K i * V.matrixᴴ

variable (K : I → CMatrix a) (L : J → CMatrix a)

theorem padded_mul (i : I) : padded V K (some i) * V.matrix = V.matrix * K i := by
  simp [padded, Matrix.mul_assoc, V.isometry]

theorem encoded_order (i : Option I) (j : Option J) (c : Fin 2) :
    orderedOp (padded V K i) (padded V L j) c * V.matrix =
      match i, j with
      | some u, some v => V.matrix * orderedOp (K u) (L v) c
      | _, _ => 0 := by
  cases i <;> cases j <;> by_cases hc : c = 0 <;>
    simp only [orderedOp, hc, ite_true, ite_false, Matrix.mul_assoc, padded_mul] <;>
    simp [padded, Matrix.mul_assoc, ← Matrix.mul_assoc (perp V),
      ← Matrix.mul_assoc V.matrixᴴ V.matrix, V.isometry]

variable [Fintype I] [Fintype J]

theorem wrap_kraus (A : Channel a a) (hA : A.map = MatrixMap.ofKraus K) :
    (wrap V A).map = MatrixMap.ofKraus (padded V K) := by
  apply LinearMap.ext
  intro ρ
  rw [wrap_apply, hA, encode_apply, compress_apply, outside_apply]
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_option,
    Matrix.mul_sum, Matrix.sum_mul, padded, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    perp_adjoint, Matrix.mul_assoc]
  exact add_comm _ _

private theorem pull_encoder (A B : CMatrix b) (ρ : CMatrix a) :
    A * (encode V).map ρ * Bᴴ = (A * V.matrix) * ρ * (B * V.matrix)ᴴ := by
  simp only [encode_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem encoded_sum (c d : Fin 2) (ρ : CMatrix a) :
    ∑ i, ∑ j, orderedOp (padded V K i) (padded V L j) c * (encode V).map ρ *
        (orderedOp (padded V K i) (padded V L j) d)ᴴ =
      (encode V).map (∑ i, ∑ j, orderedOp (K i) (L j) c * ρ * (orderedOp (K i) (L j) d)ᴴ) := by
  simp only [pull_encoder, encoded_order, Fintype.sum_option, Matrix.zero_mul, Finset.sum_const_zero,
    zero_add, map_sum]
  simp only [encode_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem on_target (F : Channel a b) (X : CMatrix (Fin 2 × a)) (c d : Fin 2) :
    controlBlock (((Channel.idChannel (Fin 2)).prod F).map X) c d =
      F.map (controlBlock X c d) := by
  ext u v
  exact MatrixMap.kron_idChannel_left_apply_slice F.map X (c,u) (d,v)

theorem control_ext {U : Type} {X Y : CMatrix (Fin 2 × U)}
    (h : ∀ c d, controlBlock X c d = controlBlock Y c d) : X = Y := by
  ext ⟨c,x⟩ ⟨d,y⟩
  exact congrFun (congrFun (h c d) x) y

theorem intertwine_switch (A B : Channel a a) (X : CMatrix (Fin 2 × a)) :
    (qSwitch (wrap V A) (wrap V B)).map (((Channel.idChannel (Fin 2)).prod (encode V)).map X) =
      ((Channel.idChannel (Fin 2)).prod (encode V)).map ((qSwitch A B).map X) := by
  obtain ⟨K,hK⟩ := MatrixMap.exists_kraus_of_choi_psd A.map A.completelyPositive
  obtain ⟨L,hL⟩ := MatrixMap.exists_kraus_of_choi_psd B.map B.completelyPositive
  have e : (qSwitch A B).map = switchMap K L := qSwitch_map_eq_ofKraus A B hK hL
  have e' : (qSwitch (wrap V A) (wrap V B)).map = switchMap (padded V K) (padded V L) :=
    qSwitch_map_eq_ofKraus _ _ (wrap_kraus V K A hK) (wrap_kraus V L B hL)
  rw [e,e']
  apply control_ext
  intro c d
  rw [switchMap_block, on_target, on_target, switchMap_block, encoded_sum]

/-- The complete encoded switch, including the interference blocks. -/
theorem encoded_switch (τ : State a) (A B : Channel a a) :
    ((Channel.idChannel (Fin 2)).prod (decode V τ)).comp
        ((qSwitch (wrap V A) (wrap V B)).comp ((Channel.idChannel (Fin 2)).prod (encode V))) =
      qSwitch A B := by
  apply Wires.channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  change ((Channel.idChannel (Fin 2)).prod (decode V τ)).map
    ((qSwitch (wrap V A) (wrap V B)).map _) = _
  rw [intertwine_switch]
  apply control_ext
  intro c d
  rw [on_target, on_target, decode_encode]

end QuantumSwitch.Code
