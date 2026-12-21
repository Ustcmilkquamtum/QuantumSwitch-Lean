import Accuracy.Optimal.Precision.Transfer
import Accuracy.Optimal.Precision.Response
import Accuracy.Lower.Frame.HistoryMap

/-!
# Moving private linear maps past every physical operation
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 720000
open scoped Kronecker

variable {n : ℕ} {T X Y : Register} {E : Type} [Fintype E] [DecidableEq E]

theorem change_one (A : E → CMatrix T) : changeRecord (T := T) 1 A = A := by
  funext i
  simp [changeRecord,Matrix.one_apply,ite_smul]

omit [DecidableEq E] in
theorem change_mul (A : E → CMatrix T) (M N : CMatrix E) :
    changeRecord (T := T) M (changeRecord N A) = changeRecord (M * N) A := by
  funext i
  simp only [changeRecord,Finset.smul_sum,Matrix.mul_apply,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]

private theorem history_aux (C : Comb T X Y n) (A : Family T E n)
    (S : Finset (Fin n)) (M : Fin n → CMatrix E) (hM : ∀ t ∉ S, M t = 1)
    (h : Fin n → E) (d : C.env) :
    lines C (fun t => changeRecord (M t) (A t)) h d =
      ∑ g, kernel M h g • lines C A g d := by
  induction S using Finset.induction_on generalizing M h with
  | empty =>
    rw [show M = fun _ => 1 from funext fun t => hM t (by simp),kernel_one]
    simp [change_one,Matrix.one_apply,ite_smul]
  | @insert s S hs ih =>
    let N := update M s 1
    have hN : ∀ t ∉ S, N t = 1 := by
      intro t ht
      by_cases he : t = s
      · simp [N,he]
      · simpa only [N,update_of_ne he] using hM t (by simp [ht,he])
    let B := fun t => changeRecord (T := T) (N t) (A t)
    have he : (fun t => changeRecord (T := T) (M t) (A t)) =
        update B s (changeRecord (M s) (B s)) := by
      funext t
      by_cases ht : t = s
      · simp [B,N,ht,change_one]
      · simp [B,N,ht]
    rw [he,lines_change]
    unfold B
    simp only [ih N hN,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_smul,kernel_record]
    simp [N]

theorem history (C : Comb T X Y n) (A : Family T E n)
    (M : Fin n → CMatrix E) (h : Fin n → E) (d : C.env) :
    lines C (fun t => changeRecord (M t) (A t)) h d =
      ∑ g, kernel M h g • lines C A g d :=
  history_aux C A Finset.univ M (by simp) h d

abbrev Factors (k K n : ℕ) := Fin n → CMatrix (Env k K)

theorem decode_history (C : Circuit k K n) (A : Fin n → Box k K) (M : Factors k K n)
    (p : Trial K) {Z : Type} (L : Matrix Z (External k K) ℂ) (h : Fin n → Env k K)
    (d : C.env) (r : Z) :
    decode (physical C (fun t => changeRecord (T := Device k K) (M t) (A t))) p L ((h,d),r) =
      ∑ g, kernel M h g * decode (physical C A) p L ((g,d),r) := by
  have ht (N : (Fin n → Env k K) → CMatrix (WireOut k K)) :
      (∑ g, N g) ⊗ₖ (1 : CMatrix (Fin k)) = ∑ g, N g ⊗ₖ (1 : CMatrix (Fin k)) := by
    ext i j
    simp [Matrix.sum_apply,Finset.sum_mul]
  simp only [decode,runVec,physical]
  rw [history (T := Device k K) C A M h d,ht]
  simp only [Matrix.smul_kronecker,
    Matrix.sum_mulVec,Matrix.smul_mulVec,Matrix.mulVec_sum,Matrix.mulVec_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

end QuantumSwitch.Accuracy.Optimal.Precision
