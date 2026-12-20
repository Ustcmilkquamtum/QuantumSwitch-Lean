import Accuracy.Lower.Encoded.ResetKraus

/-!
# Direct-sum decomposition of the ideal switch with a common reset
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QIT Matrix
open _root_.QuantumSwitch.Code
open scoped Kronecker

noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (V : ReferenceIsometry a b) (σ : QIT.State a) (A B : Channel a a)

theorem reset_composed (X : CMatrix b) :
    (reset V σ B).map ((reset V σ A).map X) =
      (encode V).map (B.map (A.map (compress V X))) +
      ((reset V σ B).comp (reset V σ A)).map (outside V X) := by
  have hc : compress V (outside V X) = 0 := by
    rw [compress_apply,outside_apply,← Matrix.mul_assoc,← Matrix.mul_assoc,adjoint_perp]
    simp
  have hp : outside V (outside V X) = outside V X := by
    rw [outside_apply,outside_apply,← Matrix.mul_assoc,← Matrix.mul_assoc,perp_idem,
      Matrix.mul_assoc _ (perp V),perp_idem]
  rw [Wires.comp_map,reset_map V σ A X,reset_map V σ A (outside V X),map_add,hc,hp,
    map_zero,map_zero,zero_add]
  congr 1
  rw [reset,Wires.comp_map,Wires.comp_map,decode_encode]

theorem reset_cross (X : CMatrix (Bit × b)) (c d : Bit) (hc : c ≠ d) :
    controlBlock ((qSwitch (reset V σ A) (reset V σ B)).map X) c d =
      (encode V).map
        (controlBlock ((qSwitch A B).map (compress (controlledIso V) X)) c d) := by
  have hr : (qSwitch (reset V σ A) (reset V σ B)).map =
      switchMap (resetKraus V σ A) (resetKraus V σ B) :=
    qSwitch_map_eq_ofKraus _ _ (reset_family V σ A) (reset_family V σ B)
  have h : (qSwitch A B).map = switchMap A.kraus B.kraus :=
    qSwitch_map_eq_ofKraus _ _ A.map_eq_ofKraus B.map_eq_ofKraus
  rw [hr,h,switchMap_block,switchMap_block,compress_control]
  have he : (c = 0 ∧ d ≠ 0) ∨ (d = 0 ∧ c ≠ 0) := by
    fin_cases c <;> fin_cases d <;> simp_all
  rcases he with ⟨he,hf⟩|⟨he,hf⟩ <;>
    simp only [Fintype.sum_sum_type,orderedOp,he,hf,ite_true,ite_false,reset_kill,
      reset_keep,Matrix.zero_mul,Matrix.mul_zero,Matrix.conjTranspose_zero,Finset.sum_const_zero,
      add_zero,map_sum] <;>
    simp only [encode_apply,compress_apply,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem reset_switch (X : CMatrix (Bit × b)) (c d : Bit) :
    controlBlock ((qSwitch (reset V σ A) (reset V σ B)).map X) c d =
      (encode V).map (controlBlock ((qSwitch A B).map (compress (controlledIso V) X)) c d) +
      if c = d then
        (if c = 0 then (reset V σ B).comp (reset V σ A)
          else (reset V σ A).comp (reset V σ B)).map (outside V (controlBlock X c c))
      else 0 := by
  by_cases hc : c = d
  · subst d
    rw [ite_eq_left rfl]
    rcases (show c = 0 ∨ c = 1 by fin_cases c <;> decide) with rfl|rfl
    · change controlBlock _ 0 0 = _
      rw [qSwitch_block_zero,qSwitch_block_zero,compress_control]
      exact reset_composed V σ A B _
    · change controlBlock _ 1 1 = _
      rw [qSwitch_block_one,qSwitch_block_one,compress_control]
      exact reset_composed V σ B A _
  · rw [ite_eq_right hc,add_zero]
    exact reset_cross V σ A B X c d hc

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
