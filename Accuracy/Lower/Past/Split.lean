import Accuracy.Lower.Past.Wave
import Accuracy.Lower.Past.Pin
import Accuracy.Lower.Past.Head

/-!
# Splitting a fixed-pattern wave at a physical time
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower.Reverse (Wave Site half stored ref target)

variable {k n : ℕ}

abbrev Back (k : ℕ) (G : Type) (s : Fin n) :=
  (J s → Frame.Pair k) × G × Fin k

variable {G : Type} {s : Fin n}

def join (s : Fin n) (k : ℕ) (G : Type) :
    Back k G s × Head k s ≃ ((Site n → Fin k) × G) where
  toFun x := (Sum.elim (fun
    | none => x.2.1
    | some i => (splice x.2.2 x.1.1 i).1) (fun
    | none => x.1.2.2
    | some i => (splice x.2.2 x.1.1 i).2),x.1.2.1)
  invFun z := ((fun j => (z.1 (stored j),z.1 (half j)),z.2,z.1 target),
    z.1 ref,fun i => (z.1 (stored i),z.1 (half i)))
  left_inv x := by
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl ?_)
    · funext j
      simp [stored,half,splice,not_le_of_gt j.property]
    · funext i
      simp [stored,half,splice,i.property]
  right_inv z := by
    refine Prod.ext ?_ rfl
    funext t
    rcases t with (_ | i) | (_ | i)
    · rfl
    · simp [stored,splice]
    · rfl
    · simp [half,splice]

def front (t : Back k G s) : Wave n (Fin k) G →ₗ[ℂ] (Head k s → ℂ) where
  toFun v x := v (join s k G (t,x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem front_apply (t : Back k G s) (v : Wave n (Fin k) G) (x : Head k s) :
    front t v x = v (join s k G (t,x)) := rfl

theorem front_mass [Fintype G] (s : Fin n) (v : Wave n (Fin k) G) :
    ∑ t : Back k G s, weight (front t v) = weight v := by
  conv_rhs => rw [weight,← (join s k G).sum_comp,Fintype.sum_prod_type]
  rfl

def assemble (z : Back k G s → Head k s → ℂ) : Wave n (Fin k) G :=
  fun p => z ((join s k G).symm p).1 ((join s k G).symm p).2

theorem front_assemble (z : Back k G s → Head k s → ℂ) (t : Back k G s) :
    front t (assemble z) = z t := by
  funext x
  rw [front_apply,assemble,Equiv.symm_apply_apply]

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
