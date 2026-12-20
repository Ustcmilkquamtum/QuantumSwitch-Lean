import Accuracy.Lower.Past.Wave
import Accuracy.Lower.Rare.PhysicalWindow
import Paper.Lower.Reverse.Residual

/-!
# Putting a selected wave back into its full trajectory
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower.Reverse (stored half ref target Site listed overwrite
  overwrite_in overwrite_out halves)
open QuantumSwitch.Accuracy.Lower.FlagWindow (mask repack replaceIndex positions list)
open QuantumSwitch (Words)

variable {k n : ℕ} (C : Protocol k n) (ω : Pattern n) (d : Address)

abbrev Full (C : Protocol k n) := Space C (Flag × Fin k) (Fin k × Words n (Fin k))
abbrev Visible (C : Protocol k n) := (Site n → Fin k) × C.env

def castOut (z : Visible C) : Full C :=
  ((z.1 ref,fun i => z.1 (stored i)),fun i => (ω i,z.1 (half i)),z.2,
    Rare.display d (z.1 target))

def undo (z : Full C) : Visible C :=
  (Sum.elim (fun
    | none => z.1.1
    | some i => z.1.2 i) (fun
    | none => z.2.2.2.2.2
    | some i => (z.2.1 i).2),z.2.2.1)

def written : Visible C ↪ Full C where
  toFun := castOut C ω d
  inj' := LeftInverse.injective (g := undo C) (by
    intro z
    refine Prod.ext ?_ rfl
    funext t
    rcases t with (_|i) | (_|i) <;> rfl)

theorem mask_read (v : Rare.State C) (z : Visible C) :
    mask C Prod.fst ω (repack C v) (written C ω d z) = wave C ω (read C d v) z := by
  rw [mask,ite_eq_left (show Prod.fst ∘ (written C ω d z).2.1 = ω from rfl)]
  rfl

theorem written_mass (v : Full C → ℂ) :
    weight (v ∘ written C ω d) ≤ weight v := by
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map (written C ω d))) (f := fun z => ‖v z‖^2)
    (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_map] at hh
  exact hh

variable (D : Positions n)

theorem written_flag (i : Fin (positions D replace ω).card) :
    ω (list D replace ω i) = replace :=
  (Finset.mem_filter.mp ((positions D replace ω).orderEmbOfFin_mem rfl i)).2

theorem written_active (z : Visible C) :
    (written C ω d z).2.1 ∘ list D replace ω =
      replaceIndex replace (Fin k) ∘ (z.1 ∘ listed (positions D replace ω)) := by
  funext i
  exact Prod.ext (written_flag ω D i) rfl

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
