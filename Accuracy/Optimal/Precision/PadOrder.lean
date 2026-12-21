import Accuracy.Optimal.Precision.PadSite
import Accuracy.Optimal.Precision.RayReadout

/-! # One positive blank correction suffices at each site -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ} [NeZero k]

namespace Blank
open Shared Shared.ColumnSite

def slot (b : Bit) (t : Fin q) : CMatrix (Fin k × Tape k q) :=
  Matrix.of fun x y => atSite t (EX b x.1 y.1) x.2 y.2

def project (b : Bit) (u : Tape k q) := (view b u,save b u)

theorem project_injective (b : Bit) : Function.Injective (project (k := k) (q := q) b) :=
  fun _ _ h => tape_recover b (congrArg Prod.snd h) (congrArg Prod.fst h)

abbrev Park (k q : ℕ) := Fin q → Option (Bit × Fin k)

theorem site_le (b : Bit) (t : Fin q) :
    let g := Prod.map (id : Fin k → Fin k) (project (q := q) b)
    slot b t ≤ (join3 (Score.port (1 : CMatrix (Fin k)) t)
      (1 : CMatrix (Park k q))).submatrix g g := by
  intro g
  let d : Fin k × Tape k q → ℂ := fun u => if u.2 t = none ∧ u.1 = 0 then 1 else 0
  have hd : 0 ≤ Matrix.diagonal d := (Matrix.posSemidef_diagonal_iff.mpr
    fun x => by unfold d; split <;> simp).nonneg
  refine (le_add_of_nonneg_right hd).trans_eq ?_
  ext ⟨y,u⟩ ⟨z,v⟩
  simp only [slot,Matrix.add_apply,Matrix.of_apply,Matrix.submatrix_apply,join3_entry,
    g,Prod.map,id_eq,project,port_entry,Matrix.one_apply,site,Matrix.diagonal_apply,d]
  by_cases h : u = v
  · subst v
    simp only [Prod.mk.injEq]
    split_ifs <;> first | rfl | grind
  simp [h]

end Blank

end QuantumSwitch.Accuracy.Optimal.Precision
