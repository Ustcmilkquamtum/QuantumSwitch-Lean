import Accuracy.Allocation.Test.Average
import Accuracy.Allocation.Test.Replacement

/-! # Leakage from the full opened vector, including the retained input -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

theorem data_support (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I))
    (x : Option (Letter I)) (d : Color) (i : I) (y : T)
    (hy : y ≠ C.D d i) (he : ∀ u, y ≠ C.E d u) :
    Physical.kraus C p Z x y (C.D d i) = 0 := by
  cases x with
  | none => simp [Physical.kraus,idle_D,hy]
  | some x => simp [Physical.kraus,erased,emit_D,he]

theorem cp_zero (X : Type) [Fintype X] [DecidableEq X] :
    MatrixMap.IsCompletelyPositive (0 : MatrixMap X X) := by
  have he : (0 : MatrixMap X X) = MatrixMap.ofKraus (fun _ : Empty => 0) := by
    apply LinearMap.ext
    intro ρ
    simp [MatrixMap.ofKraus]
  rw [he]
  exact MatrixMap.ofKraus_completelyPositive _

theorem outside_probe (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (d : Color) (i l : I) :
    ∑ j, ∑ w, ∑ z, mass (mask (fun y => ¬ sector C d y) *
      (Q j w (Matrix.single (C.F l) z 1) * ket ((0:Fin 2),C.D d i))) ≤ 4 * N * ε := by
  let P := ket ((0:Fin 2),C.D d i)
  let D := Cut.certain (C.F l)
  let B := mask (fun y => ¬ sector C d y)
  let B' := B.submatrix id (Prod.snd : Unit × T.controlled → T.controlled)
  have hz : value P B' (qSwitch A (Channel.idChannel T)).map = 0 := by
    apply zero_value hA (identity_family T)
    intro x _
    dsimp only [B']
    rw [no_ref_eval]
    ext ⟨b,y⟩ ⟨⟩
    dsimp only [B,P]
    rw [mask_eval,ket_eval,switchOp_apply]
    split
    next h =>
      split
      next hb =>
        subst b
        rw [Matrix.one_mul]
        exact data_support _ _ _ _ _ _ _ (fun he => h ⟨rfl,.inl ⟨i,he⟩⟩)
          (fun u he => h ⟨rfl,.inr (.inl ⟨u,he⟩)⟩)
      · rfl
    · rfl
  have hr : value P B' (qSwitch A D).map = 0 := by
    apply zero_value hA (certain_map (C.F l))
    intro x z
    dsimp only [B',B,P]
    rw [no_ref_eval]
    ext ⟨b,y⟩ ⟨⟩
    rw [mask_eval,ket_eval,switchOp_apply]
    split
    next h =>
      split
      next hb =>
        subst b
        have hy : C.F l ≠ y := fun he => h ⟨rfl,.inr (.inr ⟨l,he.symm⟩)⟩
        simp [Matrix.mul_apply,hy]
      · rfl
    · rfl
  have hd : MatrixMap.IsCompletelyPositive
      (D.map - MatrixMap.ofKraus (fun z : T => Matrix.single (C.F l) z 1)) := by
    rw [← certain_map,show D = Cut.certain (C.F l) from rfl,sub_self]
    exact cp_zero T
  have hu := selection hs hQ hpos D _ hd P (mass_ket _) B' (no_ref B (mask_norm _))
  rw [mix_value,hz,hr] at hu
  simpa only [B',no_ref_eval,sub_zero,mul_zero,zero_add] using hu

end QuantumSwitch.Accuracy.Allocation.Test
