import Accuracy.Optimal.Sectors.Middle
import Accuracy.Optimal.Sectors.Ceiling

/-! # The physical vector at a deterministic time -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open Precision

set_option synthInstance.maxSize 32768

/-- Complete rounds include the initial time. The second case cuts a
round after the A release and before the B call. -/
inductive Instant (q : ℕ)
  | complete (i : Fin (q+1))
  | middle (s : Fin q)

def Instant.sites : Instant q → ℕ
  | .complete i => i.val
  | .middle s => s.val + 1

variable {K R : ℕ} {E : Register}
variable (J : Recording k K q) (D : Deck (Device k K) X Y E q)

def memoryAt : Instant q → Register
  | .complete i => (D.live i).tensor (J.live i)
  | .middle s => Between J D s

variable [NeZero k] [NeZero K] (d : J.live 0) (v : D.live 0 → ℂ)
  (G : Geometry k) (O : Angles k K) (F : Frames k K)

def vector (b : Bool) : (i : Instant q) → FrameFn k i.sites (memoryAt J D i)
  | .complete i => (pair J D d v G O F b).fieldAt i
  | .middle s => between J D d v G O F b s

theorem support (ha : 4 ≤ A) (hT : 1 ≤ load q k) (hv : weight v ≤ 1)
    (hj : J.valid G) (h : J.HasBudget G d A) (hz : 0 ≤ z)
    (hz' : z ≤ 1 / Real.sqrt (load q k)) (hg : Bound (z^2) (metric G))
    (b : Bool) (i : Instant q) :
    Supports (vector J D d v G O F b i) A (load q k) := by
  cases i with
  | complete i =>
    cases b
    · exact pair_support_A J D d v G O F ha hT hv hj h hz hz' hg i
    exact pair_support_B J D d v G O F ha hT hv h i
  | middle s =>
    cases b
    · exact between_A J D d v G O F ha hT hv hj h hz hz' hg s
    exact between_B J D d v G O F ha hT hv h s

variable (S : Setting k K q R) (a : Fin q → Option (Tag K))

/-- The actual two-stage isometries and the adaptive instrument share
all their frames. Vary VA for false, VB for true. -/
def physical (b : Bool) (i : Instant q) :
    FrameFn k i.sites (memoryAt (S.protocol a) D i) :=
  vector (S.protocol a) D (S.init a) v S.G S.O F b i

theorem physical_support (ha : 4 ≤ A) (hT : 1 ≤ load q k) (hv : weight v ≤ 1)
    (hb : Fintype.card (Key K) * (6 * (R : ℝ)) ≤ A*k*load q k)
    (hz : ‖metric S.G‖ ≤ 1/Real.sqrt (load q k)) (b : Bool) (i : Instant q) :
    Supports (physical D v F S a b i) A (load q k) :=
  support (S.protocol a) D (S.init a) v S.G S.O F ha hT hv
    (S.protocol_valid a) (S.budget_valid a ha hb) (norm_nonneg _) hz
    (Bound.of_norm _) b i

theorem physical_sectors (ha : 4 ≤ A) (hT : 1 ≤ load q k) (hv : weight v ≤ 1)
    (hb : Fintype.card (Key K) * (6 * (R : ℝ)) ≤ A*k*load q k)
    (hz : ‖metric S.G‖ ≤ 1/Real.sqrt (load q k)) (b : Bool) (i : Instant q) :
    SectorBound (small A) (large A) (threshold A) (load q k)
      (physical D v F S a b i) :=
  (physical_support D v F S a ha hT hv hb hz b i).sectors

end QuantumSwitch.Accuracy.Optimal.Sectors
