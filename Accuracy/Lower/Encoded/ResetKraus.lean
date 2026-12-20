import Accuracy.Lower.Encoded.ResetTypes
import QuantumSwitch.Channels.WireMaps

/-!
# Kraus representation of the reset oracle and its coherence sectors
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QIT Matrix
open _root_.QuantumSwitch.Code
open scoped Kronecker

noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (V : ReferenceIsometry a b) (σ : QIT.State a) (A B : Channel a a)

def discarded (b : Type) [Fintype b] [DecidableEq b] (σ : QIT.State a) (A : Channel a a) :
    Channel b a := A.comp (Channel.replacer σ)

def resetKraus : ((a × a) ⊕ (b × a)) → CMatrix b :=
  Sum.elim (fun i => V.matrix * A.kraus i * V.matrixᴴ)
    (fun j => V.matrix * (discarded b σ A).kraus j * perp V)

theorem reset_map (X : CMatrix b) :
    (reset V σ A).map X =
      (encode V).map (A.map (compress V X)) +
      (encode V).map ((discarded b σ A).map (outside V X)) := by
  rw [reset,Wires.comp_map,Wires.comp_map,decode,route_apply,Circuit.id_apply,
    map_add,map_add]
  rfl

theorem reset_family : (reset V σ A).map = MatrixMap.ofKraus (resetKraus V σ A) := by
  apply LinearMap.ext
  intro X
  rw [reset_map,encode_apply,encode_apply,A.map_eq_ofKraus,
    (discarded b σ A).map_eq_ofKraus,compress_apply,outside_apply]
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_sum_type,
    resetKraus,Sum.elim_inl,Sum.elim_inr,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,perp_adjoint,
    Matrix.mul_assoc]

theorem reset_kill (i : b × a) (j : (a × a) ⊕ (b × a)) :
    resetKraus V σ A (.inr i) * resetKraus V σ B j = 0 := by
  cases j <;>
    simp only [resetKraus,Sum.elim_inl,Sum.elim_inr,Matrix.mul_assoc,
      ← Matrix.mul_assoc (perp V) V.matrix,perp_mul,Matrix.zero_mul,Matrix.mul_zero]

theorem reset_keep (i j : a × a) :
    resetKraus V σ A (.inl i) * resetKraus V σ B (.inl j) =
      V.matrix * (A.kraus i * B.kraus j) * V.matrixᴴ := by
  simp only [resetKraus,Sum.elim_inl,Matrix.mul_assoc,
    ← Matrix.mul_assoc V.matrixᴴ V.matrix,V.isometry,Matrix.one_mul]

theorem compress_control (X : CMatrix (Bit × b)) (c d : Bit) :
    controlBlock (compress (controlledIso V) X) c d = compress V (controlBlock X c d) := by
  rw [compress_apply,compress_apply,controlledIso,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
  ext x y
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,
    Finset.sum_ite_irrel]

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
