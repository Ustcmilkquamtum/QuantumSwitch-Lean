import Accuracy.Optimal.Precision.DarkEstimate
import Accuracy.Optimal.Precision.VectorPrice

/-! # Squared cost of the complete projected AB action -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

def compareAB (U D E T : ℝ) := 2*(U+2*(2*(D+E)+T))

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (p : Trial K) {D H M T J U : ℝ} {P Q V W : CMatrix (Tape k q)}
    (hc : c ≠ e) (h : S.Large) (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hM : 1 ≤ M) (hJ : 1 ≤ J) (hU : 1 ≤ U)
    (d : S.BLocal C a D) (g : S.Sector C a true 1 H P Q)
    (f : S.Sector C a false 1 H V W) (r : S.HasSignedRows C a M)
    (t : S.OrderedBounds C a T) (j : S.DefectLocal C a J)

theorem ab_screen (w : World k K) :
    Target.latent (S.mask C a)
        ((S.packet C a p).ab c e (S.paid C a c e).single (S.paid C a c e).ordered) w =
      (∑ s, S.firstClipped C a (frames w) c e (S.state C a (frames w) p) s) +
      S.screen C a *ᵥ
        (((∑ t, S.paired C a (frames w) c e (S.state C a (frames w) p) t) -
          (∑ t, S.earlyB C a (frames w) c e (S.state C a (frames w) p) t)) -
          (∑ t, S.lastB C a (frames w) c e (S.state C a (frames w) p) t)) := by
  rw [latent_apply,path_ab,all_ab]
  change S.screen C a *ᵥ (_ + _) = _
  rw [Matrix.mulVec_add,Matrix.mulVec_sum]
  simp only [project_firstU,abAtB,Finset.sum_sub_distrib]

include hc h hD hH hM hJ hU d g f r t j in
theorem ab_cost (u : CostsAtMost (fun z => weight (∑ i, S.firstClipped C a (frames z) c e
    (S.state C a (frames z) p) i)) (U*load q k^3)) :
    (Target.latent (S.mask C a)
      ((S.packet C a p).ab c e (S.paid C a c e).single (S.paid C a c e).ordered)).mass ≤
      compareAB U (2*J*M) (earlyPrice D (‖fee K S.B‖^2) H (tagCost K) M)
        (tagCost K*T) * scale k q := by
  have hu := u.mono (mul_le_mul_of_nonneg_left (show load q k ^ 3 ≤ scale k q from
    le_add_of_nonneg_right (by positivity)) (by positivity))
  have hp := S.paired_cost C a c e p h hc hJ hM j r
  have he := S.earlyB_cost C a c e p hc h hD hH hM d g f r
  have hl := S.lastB_cost C a c e p h hc t
  have hz := hu.plus (((hp.minus he).minus hl).project (S.screen_proj C a))
  apply CostsAtMost.mass
  refine hz.reduce fun w => ?_
  rw [ab_screen]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
