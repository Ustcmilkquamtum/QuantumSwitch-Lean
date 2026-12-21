import Accuracy.Optimal.Moderate.Readout
import Accuracy.Optimal.Moderate.Growth

/-!
# A causal private instrument

The index family can change size after each outcome. The classical state
specifies the next operation. Released coordinates are never read again.
All output vectors contain an index for every private outcome.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
open scoped Kronecker
variable {k n : ℕ} {X Y : Register}

/-- The memory projector is useful when some private memory vectors are
inadmissible. Completeness holds on the entire admissible subspace. -/
structure Machine (k n : ℕ) where
  Config : Type
  Memory : Config → Type
  [finite : ∀ z, Fintype (Memory z)]
  [eqDec : ∀ z, DecidableEq (Memory z)]
  start : Config
  initial : Memory start
  support : ∀ z, CMatrix (Memory z)
  support_start : support start = 1
  Outcome : Config → Fin n → Flag → Type
  [outcomes : ∀ z t f, Fintype (Outcome z t f)]
  next : ∀ z t f, Outcome z t f → Config
  op : ∀ z t f (r : Outcome z t f),
    Matrix (Fin k × Memory (next z t f r)) (Fin k × Memory z) ℂ
  bounded : ∀ z, Bound 1 ((1 : CMatrix (Fin k)) ⊗ₖ support z)
  complete : ∀ z t f, ∑ r, (op z t f r)ᴴ * op z t f r =
    (1 : CMatrix (Fin k)) ⊗ₖ support z
  compatible : ∀ z t f r, ((1 : CMatrix (Fin k)) ⊗ₖ support (next z t f r)) *
    op z t f r = op z t f r

attribute [instance] Machine.finite Machine.eqDec Machine.outcomes

namespace Machine

variable (M : Machine k n)

abbrev Event := ∀ z t f, M.Outcome z t f → Bool

def tagEvent (f : Flag) : M.Event := fun _ _ g _ => decide (g = f)

theorem op_bound (z : M.Config) (t : Fin n) (f : Flag) :
    Bound 1 (∑ r, (M.op z t f r)ᴴ * M.op z t f r) := by
  rw [M.complete]
  exact M.bounded z

end Machine

structure Ensemble (M : Machine k n) (C : Comb (Wire k) X Y n) where
  Index : Type
  [finite : Fintype Index]
  state : Index → M.Config
  selected : M.Event → Index → Finset (Fin n)
  vector : ∀ i : Index, State C → Batch C (M.Memory (state i))

attribute [instance] Ensemble.finite

namespace Ensemble

variable {M : Machine k n} {C : Comb (Wire k) X Y n} [NeZero k]

abbrev seed (M : Machine k n) (C : Comb (Wire k) X Y n) : Ensemble M C where
  Index := Unit
  state _ := M.start
  selected _ _ := ∅
  vector _ v p := if p.1 = 0 ∧ p.2.1 = M.initial then v p.2.2 else 0

abbrev advance (E : Ensemble M C) (s : Fin n) (D : Geometry k) : Ensemble M C where
  Index := Σ i : E.Index, Σ f : Flag, M.Outcome (E.state i) s f
  state j := M.next (E.state j.1) s j.2.1 j.2.2
  selected e j := submit (e (E.state j.1) s j.2.1 j.2.2) s (E.selected e j.1)
  vector j v := stageX s (M.op (E.state j.1) s j.2.1 j.2.2)
    (readSlot C s D j.2.1 (E.vector j.1 v))

def scan (M : Machine k n) (C : Comb (Wire k) X Y n) (D : Fin n → Geometry k) :
    List (Fin n) → Ensemble M C
  | [] => seed M C
  | s :: l => (scan M C D l).advance s (D s)

variable (E : Ensemble M C)

def total (v : State C) := ∑ i, weight (E.vector i v)

theorem advance_sum {A : Type} [AddCommMonoid A] (s : Fin n) (D : Geometry k)
    (F : (E.advance s D).Index → A) :
    ∑ i, F i = ∑ i : E.Index, ∑ f : Flag, ∑ r : M.Outcome (E.state i) s f,
      F ⟨i,f,r⟩ := by
  dsimp only [advance] at F ⊢
  exact Eq.trans (Fintype.sum_sigma F) (Finset.sum_congr rfl (fun i _ => Fintype.sum_sigma _))

end Ensemble


end QuantumSwitch.Accuracy.Optimal.Moderate
