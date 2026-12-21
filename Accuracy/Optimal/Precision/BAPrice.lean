import Accuracy.Optimal.Precision.BAEarlyEstimate
import Accuracy.Optimal.Precision.DelayedEstimate
import Accuracy.Optimal.Precision.VectorPrice
import Accuracy.Optimal.Shared.ADiagonal

/-! # Squared cost of the complete BA action in either orientation -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

def compareBA (E T A : ℝ) := 2*(2*(2*(E+T)+T)+A)

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

theorem ba_cost (p : Trial K) {V W : CMatrix (Tape k q)} {D M N Y U L H T J : ℝ}
    (hc : c ≠ e) (h : S.Large) (hM : 1 ≤ M) (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hU : 1 ≤ U) (hL : 1 ≤ L) (hH : 1 ≤ H) (hD : 1 ≤ D) (hJ : 1 ≤ J)
    (f : S.HasFront C a V M) (b : S.HasBack C a V N) (y : S.HasInsertion C a Y)
    (u : S.HasRows C a U) (d : S.LinkRows C a L) (g : S.Sector C a false 1 H V W)
    (r : S.BLocal C a D) (t : S.OrderedBounds C a T) (j : S.CoincidentLocal C a J) :
    ((S.packet C a p).ba c e S.G S.O (S.paid C a c e).reverse).mass ≤
      compareBA (D*testPrice H U L M N Y) (tagCost K*T)
        (J*tagCost K*‖fee K S.B‖^2) * scale k q := by
  have h₁ := S.earlyA_cost C a c e p hc h hM hN hY hU hL hH hD f b y u d g r
  have h₂ := S.laterA_cost C a c e p h hc t
  have h₃ := S.laterB_cost C a c e p h hc t
  have h₄ := CostsAtMost.uniform (fun z : World k K =>
    S.a_diagonal_cost C a (frames z) c e p h hc hJ j)
  have hz := ((h₁.plus h₂).plus h₃).plus h₄
  apply CostsAtMost.mass
  refine hz.reduce fun w => ?_
  rw [path_ba,all_ba]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
