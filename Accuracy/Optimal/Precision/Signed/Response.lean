import Accuracy.Optimal.Precision.Signed.History

/-! # Pulling each history block through the circuit's first call -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable (E : Epoch k K) {X Y : Register}
    (P : Round (Device k K) X Y) (A : Box k K)

def transact (L : CMatrix (Env k K)) :=
  Iso.back P.U (innerStep (T := Device k K) A (changeRecord L A) ⊗ₖ (1 : CMatrix P.R))

theorem transact_le {L : CMatrix (Env k K)} {t : ℝ}
    (h : innerStep (T := Device k K) A (changeRecord L A) ≤ t • (1 : CMatrix (Port k K))) :
    transact P A L ≤ t • (1 : CMatrix X) := by
  refine (Iso.back_mono P.U (Iso.right_mono h
    (zero_le_one (α := CMatrix P.R)))).trans_eq ?_
  rw [Matrix.smul_kronecker,Matrix.one_kronecker_one,Iso.back_scale,Iso.back_one P.isoU]

theorem response (L : E.hist → CMatrix (Env k K)) (V : BankValue k K R) :
    Live.response (M := E.state R) (Y := P.firstWire) (P.firstCall A) (onHistory E L V) =
      onHistory E (fun i => transact P A (L i)) V := by
  ext ⟨x,i,m⟩ ⟨z,j,n⟩
  rw [Live.response_entry]
  by_cases hi : i = j
  · subst j
    rw [at_history,transact,Iso.back,← P.firstCall_pull]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [at_history]
    ring
  · simp [off_history E _ _ _ _ hi]

theorem response_le (hA : innerStep (T := Device k K) A A = 1)
    {L : E.hist → CMatrix (Env k K)} {V : BankValue k K R} {t : ℝ}
    (hv : ∀ i, 0 ≤ V (E.bank i))
    (h : ∀ i, innerStep (T := Device k K) A (changeRecord (L i) A) ≤
      t • (1 : CMatrix (Port k K))) :
    Live.response (M := E.state R) (Y := P.firstWire) (P.firstCall A)
      (onHistory E (fun i => 1 + L i) V) ≤
        (1+t) • ((1 : CMatrix X) ⊗ₖ E.value V) := by
  rw [history_sum,Live.response,Matrix.kronecker_add,Iso.back_add,add_smul,one_smul]
  exact add_le_add (Live.response_id (Y := P.firstWire) (P.firstCall_iso hA) _).le
    ((response E P A L V).le.trans (history_le E hv fun i => transact_le P A (h i)))


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
