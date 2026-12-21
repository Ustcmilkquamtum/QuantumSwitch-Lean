import Accuracy.Optimal.Precision.Setting
import Accuracy.Optimal.Precision.PrivatePotential

/-!
# A potential on any selected set of helper cells

The axis assigned to a cell is fixed during the protocol. Unused
cells carry identity weights, and a helper at such a cell preserves
the entire potential exactly. The decrease elsewhere is on the
chosen input direction compressed to that cell's active space.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared Gaussian Moments
open scoped MatrixOrder ComplexOrder Kronecker

variable {R : ℕ}

structure Tilt (k K : ℕ) where
  use : Key K → Bool
  active : ∀ i, use i → shrinks i
  w : Key K → (Fin k → ℂ)
  unit : ∀ i, lengthSq (w i) ≤ 1

namespace Tilt

variable (T : Tilt k K) (D : Bank k K)

def cell (R : ℕ) (η : ℝ) (i : Key K) (b : Bool) (P : Pool k) : CMatrix (P.space R b) :=
  if T.use i then Iso.back (P.carrier R b).put (liveValue P.n R (P.active b) (T.w i) η)
  else 1

def atCell (R : ℕ) (η : ℝ) : Bank.Cost k K R :=
  fun i P => T.cell R η i (shrinks i) P

theorem atCell_unused (i : Key K) (P : Pool k) (h : T.use i = false) (η : ℝ) :
    T.atCell R η i P = 1 := by
  simp [atCell,cell,h]
  rfl

theorem cell_on (i : Key K) (P : Pool k) (h : T.use i) (η : ℝ) :
    T.cell R η i true P = P.value R (T.w i) η := by
  simp [cell,h,Pool.value]

def value (R : ℕ) (η : ℝ) : CMatrix (D.bundle R) := D.potential (T.atCell R η)

theorem lower_cell {η : ℝ} (hr : 0 < R) (ha : 0 ≤ η) (hb : η ≤ 1/4)
    (i : Key K) (P : Pool k) : 1 ≤ T.atCell R η i P := by
  unfold atCell cell
  split
  · exact (P.carrier R (shrinks i)).restrict_lower
      (retained_le_liveValue P.n hr (P.active_proj _) (T.unit i) ha hb)
  · exact le_rfl

theorem lower {η : ℝ} (hr : 0 < R) (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    1 ≤ T.value D R η :=
  D.potential_lower fun i => T.lower_cell hr ha hb i _

end Tilt

end QuantumSwitch.Accuracy.Optimal.Precision
