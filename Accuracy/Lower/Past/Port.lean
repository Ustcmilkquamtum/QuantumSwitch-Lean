import Accuracy.Lower.Past.Position
import Accuracy.Lower.Past.Spill

/-!
# Restricting the common row projection to a selected visible outcome
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower
open QuantumSwitch.Paper.Lower.Reverse (stored half ref target listed halves overwrite
  overwrite_in overwrite_out ports Block)
open QuantumSwitch.Accuracy.Lower.FlagWindow (mask repack replaceIndex positions list)
open QuantumSwitch.Young (rowCut)

variable {k n : ℕ} (C : Protocol k n) (ω : Pattern n) (d : Address) (D : Positions n)

theorem written_put (z : Visible C) (a : Words (positions D replace ω).card (Fin k)) :
    written C ω d ((ports (listed (positions D replace ω))).put z a) =
      ((written C ω d z).1,
        overwrite (list D replace ω).toEmbedding (written C ω d z).2.1
          (replaceIndex replace (Fin k) ∘ a),(written C ω d z).2.2) := by
  let E := list D replace ω
  let H := halves E
  let y := overwrite H z.1 a
  change ((y ref,fun i => y (stored i)),fun i => (ω i,y (half i)),z.2,
      Rare.display d (y target)) = _
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext rfl ?_))
  · exact overwrite_out H (by simp [H,half,ref]) _ _
  · funext i
    exact overwrite_out H (by simp [H,half,stored]) _ _
  · funext i
    change (ω i,y (half i)) = overwrite E.toEmbedding (written C ω d z).2.1
      (replaceIndex replace (Fin k) ∘ a) i
    by_cases hi : ∃ j, E j = i
    · obtain ⟨j,rfl⟩ := hi
      have he : y (half (E j)) = a j := overwrite_in H _ _ j
      rw [he,show ω (E j) = replace from written_flag ω D j]
      exact (overwrite_in E.toEmbedding (written C ω d z).2.1
        (replaceIndex replace (Fin k) ∘ a) j).symm
    · have hn := not_exists.mp hi
      have he : y (half i) = z.1 (half i) := overwrite_out H
        (by intro j; simpa [H,half] using hn j) _ _
      rw [he,overwrite_out E.toEmbedding hn]
      rfl
  · exact congrArg (Rare.display d) (overwrite_out H (by simp [H,half,target]) _ _)

theorem written_lift (v : Rare.State C) (M : CMatrix (Words (positions D replace ω).card (Fin k)))
    (z : Visible C) :
    Environment.lift C (replaceIndex replace (Fin k)) (list D replace ω) M
      (mask C Prod.fst ω (repack C v)) (written C ω d z) =
      (ports (listed (positions D replace ω))).act M (wave C ω (read C d v)) z := by
  rw [Environment.lift_of_record _ _ _ _ _ _ _ (written_active C ω d D z),
    Reverse.Block.act_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← written_put,mask_read]
  rfl

theorem spill_le (v : Rare.State C) :
    weight (spill (positions D replace ω) (wave C ω (read C d v))) ≤
      yLoss C D v (256*k) ω := by
  let M := rowCut (Fin k) (positions D replace ω).card (256*k)
  let z := mask C Prod.fst ω (repack C v)
  let H := Environment.lift C (replaceIndex replace (Fin k)) (list D replace ω) M z
  have he : spill (positions D replace ω) (wave C ω (read C d v)) =
      (z-H) ∘ written C ω d := by
    rw [spill,above,below,Fintype.card_fin,Reverse.Block.act_sub,Reverse.Block.act_one]
    funext t
    simp only [H,z,Function.comp_apply,Pi.sub_apply,written_lift,mask_read]
    rfl
  rw [he]
  exact written_mass _ _ _ _

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
