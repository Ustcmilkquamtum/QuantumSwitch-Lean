import Accuracy.Optimal.Precision.Types

/-!
# Separate helper memories

A submission changes just one cell. The key contains the orientation,
the actual group, and the chosen coordinate, even when the two entries
of a tag agree. A test branch does not read or update a cell.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

abbrev Cell (K : ℕ) := Fin K × Bit × Bit
abbrev Ledger (K : ℕ) (E : Type) := Cell K → E

def key (a : Tag K) (c b : Bit) : Cell K := (angle a c,c,b)

@[simp] theorem key_eq (a d : Tag K) (c h b j : Bit) :
    key a c b = key d h j ↔ angle a c = angle d h ∧ c = h ∧ b = j := by simp [key]

theorem opposite_key (a : Tag K) (b j : Bit) : key a 0 b ≠ key a 1 j := by simp

theorem distinct_coordinate (a : Tag K) (c : Bit) : key a c 0 ≠ key a c 1 := by simp

theorem four_distinct (a : Tag K) :
    Function.Injective (fun p : Bit × Bit => key a p.1 p.2) := by
  rintro ⟨c,b⟩ ⟨d,j⟩ h
  exact Prod.ext ((key_eq _ _ _ _ _ _).mp h).2.1 ((key_eq _ _ _ _ _ _).mp h).2.2

namespace Ledger

variable {E : Type}

/-- Only helper branches call this update. -/
def submit (M : Ledger K E) (a : Tag K) (c b : Bit) (e : E) : Ledger K E :=
  Function.update M (key a c b) e

@[simp] theorem submit_here (M : Ledger K E) (a : Tag K) (c b : Bit) (e : E) :
    submit M a c b e (key a c b) = e := Function.update_self _ _ _

theorem submit_elsewhere (M : Ledger K E) (a : Tag K) (c b : Bit) (e : E)
    {t : Cell K} (h : t ≠ key a c b) : submit M a c b e t = M t :=
  Function.update_of_ne h _ _

theorem submit_other_group (M : Ledger K E) (a : Tag K) (c d b j : Bit) (e : E)
    (h : c ≠ d) : submit M a c b e (key a d j) = M (key a d j) :=
  submit_elsewhere _ _ _ _ _ (by simp [Ne.symm h])

theorem submit_other_coordinate (M : Ledger K E) (a : Tag K) (c b j : Bit) (e : E)
    (h : b ≠ j) : submit M a c b e (key a c j) = M (key a c j) :=
  submit_elsewhere _ _ _ _ _ (by simp [Ne.symm h])

theorem submit_other_orientation (M : Ledger K E) (a : Tag K) (c b : Bit) (e : E)
    {u : Fin K} (h : u ≠ angle a c) :
    submit M a c b e (u,c,b) = M (u,c,b) :=
  submit_elsewhere _ _ _ _ _ (by simp [key,h])

end Ledger

/-- Stack the two group survivors, and also the two conjugate B
survivors on X. The range is the intersection of the kernels of the
excluded directions. -/
def survives (A : Ledger K (CMatrix (Fin k))) (B : Bit → CMatrix (Fin k))
    (a : Fin K) (b : Bit) (v : Fin k → ℂ) : Prop :=
  (∀ c, A (a,c,b) *ᵥ v = v) ∧ (b = 0 → ∀ c, B c *ᵥ v = v)

theorem survives_a (A : Ledger K (CMatrix (Fin k))) (B : Bit → CMatrix (Fin k))
    (a : Tag K) (c b : Bit) {v : Fin k → ℂ} (h : survives A B (angle a c) b v) :
    A (key a c b) *ᵥ v = v := h.1 c

theorem survives_b (A : Ledger K (CMatrix (Fin k))) (B : Bit → CMatrix (Fin k))
    (a : Tag K) (c d : Bit) {v : Fin k → ℂ} (h : survives A B (angle a c) 0 v) :
    B d *ᵥ v = v := h.2 rfl d

end QuantumSwitch.Accuracy.Optimal.Precision
