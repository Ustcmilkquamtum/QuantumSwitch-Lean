import Accuracy.Optimal.Precision.FinalControl

/-!
# Lifting a rule on private records to an adapted operator
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript

variable {q t : ℕ}

/-- A family of transcript operations, used from time `t` onward. -/
structure Propagation (D : DoubleTape k K q) (t : ℕ) where
  live : ∀ i : Fin (q+1), D.live i → CMatrix (Transcript k i.val i.val)
  mid : ∀ i : Fin q, D.mid i → CMatrix (Transcript k (i.val+1) i.val)
  first : ∀ i, t ≤ atA i → Propagates (snocA k i.val i.val) (D.A i) (live i.castSucc) (mid i)
  second : ∀ i, t ≤ atB i →
    Propagates (snocB k (i.val+1) i.val) (D.B i) (mid i) (live i.succ)

namespace PhysicalPlan

variable {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
    (L : PhysicalPlan C P d) (H : Propagation L.tapes t)

def realize := L.showControl (H.live (Fin.last q))

def liveControl (i : Fin (q+1)) : CMatrix (L.live i) :=
  control (L.deck.live i) (H.live i)

def midControl (i : Fin q) : CMatrix (L.mid i) :=
  control (L.deck.gate i).firstWire (H.mid i)

theorem first_carries (i : Fin q) (h : t ≤ atA i) (M : Box k K) :
    Carries (L.midControl H i) (L.liveControl H i.castSucc) (L.first M i) :=
  (H.first i h).carries (Y := (L.deck.gate i).firstWire) ((L.deck.gate i).firstCall M)

theorem second_carries (i : Fin q) (h : t ≤ atB i) (M : Box k K) :
    Carries (L.liveControl H i.succ) (L.midControl H i) (L.second M i) :=
  (H.second i h).carries (X := (L.deck.gate i).firstWire) ((L.deck.gate i).secondCall M)

variable [NeZero k] [NeZero K] (G : Geometry k) (O : Angles k K) (F : Frames k K)

def spectator : (L.plan G O F).Spectator t (L.realize H) where
  live i _ := L.liveControl H i
  mid i _ := L.midControl H i
  final _ := L.close_carries _
  first i h := L.first_carries H i h _
  second i h := L.second_carries H i h _

theorem realize_local (h : t ≤ 2*q) :
    (L.plan G O F).filtration.Local t (L.realize H) :=
  (L.spectator H G O F).adapted h

theorem realize_beforeA (i : Fin q) (h : t ≤ atA i) (M : Box k K) :
    L.realize H * L.insertA G O F i M = L.insertA G O F i M * L.realize H :=
  (L.spectator H G O F).before_A i h (L.first_carries H i h M)

theorem realize_beforeB (i : Fin q) (h : t ≤ atB i) (M : Box k K) :
    L.realize H * L.insertB G O F i M = L.insertB G O F i M * L.realize H :=
  (L.spectator H G O F).before_B i h (L.second_carries H i h M)

theorem realize_markA (i : Fin q) (H : Propagation L.tapes (atA i + 1))
    (h : (L.first (boxA G O F) i)ᴴ * L.midControl H i * L.first (boxA G O F) i = 0) :
    (L.plan G O F).filtration.Mark (atA i) (L.realize H) :=
  ⟨L.realize_local H G O F (by unfold atA; omega),
    ((L.plan G O F).siteA i).site_blind
      ((L.spectator H G O F).middle i le_rfl).direct h⟩

theorem realize_markB (i : Fin q) (H : Propagation L.tapes (atB i + 1))
    (h : (L.second (boxB F) i)ᴴ * L.liveControl H i.succ * L.second (boxB F) i = 0) :
    (L.plan G O F).filtration.Mark (atB i) (L.realize H) :=
  ⟨L.realize_local H G O F (by unfold atB; omega),
    ((L.plan G O F).siteB i).site_blind
      ((L.spectator H G O F).through i.succ (by rw [Fin.val_succ]; unfold atB; omega)).direct h⟩

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
