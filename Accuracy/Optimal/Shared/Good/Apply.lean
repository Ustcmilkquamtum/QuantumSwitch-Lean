import Accuracy.Optimal.Shared.Good.Mean
import Accuracy.Optimal.Shared.Good.Raw

/-! # Pulling a test on the private memory back through a capture -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision

variable {K n : ℕ} {C : Precision.Circuit k K n} {X : Type} [Fintype X]
   (S : Capture C X) (p : Trial K) (A : Operators C)

def slice (p : Trial K) (A : Operators C) (y : WireOut k K) (t : Fin k) (e : Trace C) :=
  runVec A (input k p) e (y,t)

theorem slice_mul (U : CMatrix X) (y : WireOut k K) (t : Fin k) :
    (fun x => (((1 : CMatrix (WireOut k K)) ⊗ₖ
      (U ⊗ₖ (1 : CMatrix (Fin k)))) *ᵥ S.emit p A) (y,x,t)) =
      (U * S.W) *ᵥ slice p A y t := by
  rw [← Matrix.mulVec_mulVec]
  funext x
  simp only [Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type (α₁ := WireOut k K) (α₂ := Capture.Hidden k X),
    Fintype.sum_prod_type (α₁ := X) (α₂ := Fin k),Matrix.one_apply,ite_mul,mul_ite,
    mul_one,one_mul,zero_mul,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

theorem captured_test [DecidableEq X] (U : CMatrix X) (hp : IsStarProjection U)
    {r : ℝ} (hw : Iso.back S.W U ≤ r • 1) :
    weight (((1 : CMatrix (WireOut k K)) ⊗ₖ (U ⊗ₖ (1 : CMatrix (Fin k)))) *ᵥ
      S.emit p A) ≤ r*weight (S.emit p A) := by
  rw [weight_prod,weight_prod (S.emit p A),Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [weight_prod_right,weight_prod_right (fun x => S.emit p A (y,x)),Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [slice_mul]
  change _ ≤ r * weight (S.W *ᵥ slice p A y t)
  rw [Precision.iso_weight S.iso,← energy_one,energy_pull,Matrix.mul_one,Matrix.conjTranspose_mul,
    show Uᴴ = U from hp.isSelfAdjoint,← Matrix.mul_assoc,Matrix.mul_assoc S.Wᴴ,
    hp.isIdempotentElem.eq]
  exact (energy_mono hw _).trans_eq (by rw [scale_energy,energy_one])

end QuantumSwitch.Accuracy.Optimal.Shared.Good
