import Accuracy.Optimal.Precision.TestProbe
import Accuracy.Optimal.Precision.Probe

/-!
# An unmarked B slot and the normalized insertion on its preceding A slot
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
open Moments Recording

namespace Setting

variable [NeZero k] [NeZero K] {q R : ℕ} (S : Setting k K q R)

include S in
theorem pay_B (D : Bank k K) (h : D.charge R q q) (x y : Env k K) :
    pay (invoiceB (fun _ => 1)) x y D =
      (1 : CMatrix (Env k K)) x y • (1 : CMatrix (D.bundle R)) := by
  have hh := (Routing.valid_iff _).mp (S.valid_B D h)
  rw [pay,invoiceB,hh]
  ext i j
  rcases x with ⟨r,x⟩
  rcases y with ⟨t,y⟩
  by_cases he : r = t <;> by_cases hp : x = y <;> simp [Pipe.port,Matrix.one_apply,he,hp]

def single (G : Geometry k) (p r : Pair k) : CMatrix (PairEnv k K) :=
  adjust G p r ⊗ₖ (1 : CMatrix (Env k K))

theorem sum_evaluate (D : Bank k K) (h : D.charge R q q) (p r : Pair k)
    (x y : PairEnv k K) :
    (∑ a, S.evaluateAt (some a) (S.adjustProbe a (unit p r)) (fun _ => 1) x y D) =
      ((K:ℂ)^2 * single S.G p r x y) • (1 : CMatrix (D.bundle R)) := by
  change (∑ a, pay (S.invoiceA (some a) (S.adjustProbe a (unit p r))
    (pay (invoiceB (fun _ => 1)) x.2 y.2)) x.1 y.1 D) = _
  rw [pay_average S D h,pay_B S D h,smul_smul,mul_assoc]
  rfl

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
