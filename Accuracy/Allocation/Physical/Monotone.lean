import Accuracy.Allocation.Physical.Selected
import Accuracy.Allocation.Physical.Boost
import Accuracy.Allocation.Test.Subrealizes
import QuantumSwitch.Circuits.Comb

/-!
# Dropping the extra tilted outcome

The positive residual holds at the level of maps, so any finite
reference may be carried through the same selection.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {T X Y : Register} {S : Type} [DecidableEq S] {Ω : Finset S} {M N : ℕ}

theorem cp_plus {A B : MatrixMap X Y} (hA : A.IsCompletelyPositive)
    (hB : B.IsCompletelyPositive) : (A+B).IsCompletelyPositive := by
  have he : MatrixMap.choi (A+B) = MatrixMap.choi A + MatrixMap.choi B := by ext; rfl
  rw [MatrixMap.IsCompletelyPositive,he]
  exact Matrix.PosSemidef.add hA hB

theorem cp_same (A : MatrixMap X Y) : (A-A).IsCompletelyPositive := by
  rw [sub_self,MatrixMap.IsCompletelyPositive]
  have he : MatrixMap.choi (0 : MatrixMap X Y) = 0 := by ext; rfl
  rw [he]
  exact Matrix.PosSemidef.zero

theorem run_difference (d : Circuit (Circuit.homPorts S T) X Y Ω)
    (F G : S → MatrixMap T T)
    (hf : ∀ s, (F s).IsCompletelyPositive) (hg : ∀ s, (G s).IsCompletelyPositive)
    (hd : ∀ s, (F s - G s).IsCompletelyPositive) :
    (d.run F - d.run G).IsCompletelyPositive := by
  induction d with
  | finish D => exact cp_same _
  | query s hs R next ih =>
    let L := (Channel.idChannel R).map
    have hk : MatrixMap.kron (F s-G s) L =
        MatrixMap.kron (F s) L - MatrixMap.kron (G s) L := by
      have hh := Circuit.kron_add_smul_left (F s-G s) (G s) L 1
      rw [one_smul,sub_add_cancel,one_smul] at hh
      exact eq_sub_of_add_eq hh.symm
    have h₀ := MatrixMap.isCompletelyPositive_comp _ _ ih
      (MatrixMap.isCompletelyPositive_kron _ _ (hf s) (Channel.idChannel R).completelyPositive)
    have h₁ := MatrixMap.isCompletelyPositive_comp _ _ (next.run_cp G hg)
      (MatrixMap.isCompletelyPositive_kron _ _ (hd s) (Channel.idChannel R).completelyPositive)
    change MatrixMap.IsCompletelyPositive ((next.run G).comp (MatrixMap.kron (F s-G s) L)) at h₁
    have h := cp_plus (X := T.tensor R) (Y := _) h₀ h₁
    rw [hk, LinearMap.comp_sub,LinearMap.sub_comp] at h
    unfold L at h
    rw [sub_add_sub_cancel] at h
    exact h
  | branch D next ih =>
    rw [Circuit.run,Circuit.run,← Finset.sum_sub_distrib]
    refine Circuit.cp_sum _ fun i => ?_
    rw [← LinearMap.sub_comp]
    exact MatrixMap.isCompletelyPositive_comp _ _ (ih i) (D.cp i)

theorem selected_difference (c : SwitchCircuit T M N) (A A' B : MatrixMap T T)
    (ha : A.IsCompletelyPositive) (ha' : A'.IsCompletelyPositive)
    (hb : B.IsCompletelyPositive) (hd : (A-A').IsCompletelyPositive) :
    (selected c A B - selected c A' B).IsCompletelyPositive := by
  rw [selected,selected,← Finset.sum_sub_distrib]
  refine Circuit.cp_sum _ fun t => run_difference _ _ _ ?_ ?_ ?_
  · rintro (i|i)
    · exact ha
    · simp only [onlyB,Sum.elim_inr]
      split
      · exact hb
      · exact (Channel.idChannel _).completelyPositive
  · rintro (i|i)
    · exact ha'
    · simp only [onlyB,Sum.elim_inr]
      split
      · exact hb
      · exact (Channel.idChannel _).completelyPositive
  · rintro (i|i)
    · exact hd
    · exact cp_same (X := T) (Y := T) (onlyB (T := T) (M := M) t A B (.inr i))

variable {I : Type} [Fintype I] [DecidableEq I] (C : Layout I T)
  (p w : ℝ) (Z : CMatrix (Pair I))

theorem boosted_difference :
    (MatrixMap.ofKraus (boosted C p w Z) -
      MatrixMap.ofKraus (subKraus C p Z (shrink p w) (Real.sqrt w))).IsCompletelyPositive := by
  have he : MatrixMap.ofKraus (boosted C p w Z) -
      MatrixMap.ofKraus (subKraus C p Z (shrink p w) (Real.sqrt w)) =
      Comb.lift (complete C (shrink p w)) := by
    apply LinearMap.ext
    intro X
    rw [LinearMap.sub_apply,Comb.lift_apply]
    simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_option,boosted,
      subKraus,add_sub_cancel_right]
  rw [he]
  exact MatrixMap.ofKraus_completelyPositive _

end QuantumSwitch.Accuracy.Allocation.Physical
