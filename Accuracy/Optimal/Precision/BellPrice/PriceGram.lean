import Accuracy.Optimal.Precision.BellPrice.PairOp
import Accuracy.Optimal.Precision.BellPrice.Forms

/-!
# A single price for every outcome

In split coordinates each observed Gram matrix factors. The price
dominates the second factor uniformly, so the completeness inequality
of the readout removes the first factor.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Shared.ColumnSite

variable [NeZero k] [NeZero K]

namespace Setting

variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

open Double

theorem liftPrice_nonneg {P : CMatrix (Tape k q)} (h : 0 ≤ P) :
    0 ≤ liftPrice S C a P := by
  have hh : 0 ≤ P ⊗ₖ (1 : CMatrix (S.Rest C a)) :=
    (h.posSemidef.kronecker Matrix.PosSemidef.one).nonneg
  simpa only [liftPrice,show Iso.perm (0 : CMatrix (Tape k q × S.Rest C a))
    (S.dropTape C a) (S.dropTape C a) = 0 by rfl] using
    Iso.perm_mono (S.dropTape C a) hh

variable (J : Readout k (S.Outside C a)) (M : J.labels → CMatrix (Tape k q × Fin k))

def pay (z : J.labels) : Matrix (Tape k q × (J.spread (S.refSplit C a)).dest z) (S.Evidence C a) ℂ :=
  S.observe C a (J.spread (S.refSplit C a)) z * S.pairOp C a 1 (M z)

theorem pay_gram (z : J.labels) :
    (S.pay C a J M z)ᴴ * S.pay C a J M z =
      S.pairOp C a ((J.K z)ᴴ * J.K z) ((M z)ᴴ * M z) := by
  rw [pay,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (S.observe C a (J.spread (S.refSplit C a)) z),
    spread_gram,pairOp_star,pairOp_mul,pairOp_mul]
  simp only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

theorem pay_total {P : CMatrix (Tape k q)} (hp : 0 ≤ P)
    (hm : ∀ z, (M z)ᴴ * M z ≤ P ⊗ₖ (1 : CMatrix (Fin k))) :
    ∑ z, (S.pay C a J M z)ᴴ * S.pay C a J M z ≤ liftPrice S C a P := by
  have hP : 0 ≤ P ⊗ₖ (1 : CMatrix (Fin k)) :=
    (hp.posSemidef.kronecker Matrix.PosSemidef.one).nonneg
  have hK (z : J.labels) : 0 ≤ (J.K z)ᴴ * J.K z :=
    (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  rw [liftPrice_pair]
  simp_rw [S.pay_gram C a J M]
  refine (Finset.sum_le_sum fun z _ =>
    S.pairOp_mono C a (hK z) le_rfl hP (hm z)).trans ?_
  rw [← pairOp_sum_left]
  exact S.pairOp_mono C a (Finset.sum_nonneg fun z _ => hK z) J.total hP le_rfl

theorem pay_cost {P : CMatrix (Tape k q)} (hp : 0 ≤ P)
    (hm : ∀ z, (M z)ᴴ * M z ≤ P ⊗ₖ (1 : CMatrix (Fin k))) (u : Film k K (S.Evidence C a)) :
    ∑ z, (Film.act (S.pay C a J M z) u).mass ≤
      (u.duet (Film.act (liftPrice S C a P) u)).re :=
  Film.cost_total (T := fun z => Register.of (Tape k q × (J.spread (S.refSplit C a)).dest z)) (S.pay C a J M) (S.pay_total C a J M hp hm) u


end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
