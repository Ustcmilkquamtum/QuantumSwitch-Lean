import Accuracy.Optimal.Shared.BPrice.Mixture
import Accuracy.Optimal.Precision.DiagonalCut

/-! # Operator identities on the input cut, including the full comb environment -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript PhysicalPlan

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))
  (F : Frames k K) (n : (S.staged C a).tapes.mid s) (b : Bit)

variable (X Y : CMatrix (Fin k))

def mix :=
  (tariff k : ℂ) •
    ((2 * X.trace) • stage S C a e s F n 0 (S.activeY C a s n * Y * S.activeY C a s n) +
      (S.activeY C a s n * Y * S.activeY C a s n).trace • stage S C a e s F n 1 X)

theorem meter :
    S.retainB C a F s *
        ((1 : CMatrix (Transcript k (s.val+1) s.val)) ⊗ₖ sector X Y e S C a s n) *
        (S.retainB C a F s)ᴴ =
      mix S C a e s F n X Y := by
  simp only [sector,stages,mix,map_smul,map_add,Matrix.smul_kronecker,Matrix.kronecker_smul,
    Matrix.add_kronecker,Matrix.kronecker_add,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_add,Matrix.add_mul]
  rfl

def reduced (M : CMatrix (S.Evidence C a)) :=
  (S.law C a F).filtration.cut (atB s) * M * (S.law C a F).filtration.cut (atB s)

theorem reduced_piece :
    reduced S C a s F (S.piece C a false s e e X Y 1) =
      ∑ n, mix S C a e s F n X Y := by
  have hc : (S.law C a F).filtration.cut (atB s) =
      S.retainB C a F s * (S.retainB C a F s)ᴴ := (S.law C a F).cut_mid s
  have hh (M : CMatrix (S.Evidence C a)) :
      reduced S C a s F M = S.retainB C a F s * Iso.back (S.retainB C a F s) M *
        (S.retainB C a F s)ᴴ := by
    simp only [reduced,hc,Iso.back,Matrix.mul_assoc]
  rw [hh,Setting.piece,retained,branches,
    tensor_sum,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun n _ => meter S C a e s F n X Y

theorem reduced_overlap {u v : S.Evidence C a → ℂ}
    (hu : (S.law C a F).filtration.Past (atB s) u)
    (hv : (S.law C a F).filtration.Past (atB s) v) (M : CMatrix (S.Evidence C a)) :
    overlap u (M *ᵥ v) = overlap u (reduced S C a s F M *ᵥ v) := hu.sandwich hv M

theorem port_sum (y z : Fin k) :
    S.portX C a F e s y z = ∑ n, V S C a e s F n y z := by
  simp only [Setting.portX,Setting.inputX,V,stage,LinearMap.coe_mk,AddHom.coe_mk,
    ← Matrix.sum_mul,← Matrix.mul_sum,← tensor_sum,Matrix.sum_single_one]
  rfl

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
