import Accuracy.Optimal.Precision.Signed.Invoice
import Accuracy.Optimal.Precision.RouteCross
import Accuracy.Optimal.Precision.TestProbe

/-! # The same potential watches the two coordinates in every A memory -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable (u v : Axes k)

def track (K : ℕ) (u v : Axes k) : Tilt k K where
  use i := match i with
    | .inl _ => true
    | .inr _ => false
  active i := by
    rcases i with ⟨a,j,b⟩|i
    · exact fun _ => rfl
    · exact fun h => Bool.noConfusion h
  w i := match i with
    | .inl (_,j,b) => (if b = 0 then u else v).dir j
    | .inr _ => 0
  unit i := by
    rcases i with ⟨a,j,b⟩|i
    · exact ((if b = 0 then u else v).unit j).le
    · exact show lengthSq (0 : Fin k → ℂ) ≤ 1 by simp [lengthSq]

def coordinate (b : Bit) : CMatrix (Record k) :=
  groups fun c => factorOn b (ray ((if b = 0 then u else v).dir c))

theorem both_coordinates : coordinate u v 0 + coordinate u v 1 = rawTest u v := by
  ext ⟨a,x⟩ ⟨b,y⟩
  by_cases h : a = b <;> simp [coordinate,rawTest,both,groups,h,factorOn]

theorem damping (b : Bit) (η : ℝ) (A : CMatrix (Record k)) :
    ∑ c, Iso.back (choosePair c b A) ((1 : CMatrix (Fin k)) ⊗ₖ
        damp ((if b = 0 then u else v).dir c) η) =
      Iso.back (keepRaw A) (1 - η • coordinate u v b) := by
  simp only [choose_back]
  rw [← Iso.back_sum,sum_diagonal_moves]
  congr 1
  rw [← groups_id]
  ext ⟨c,x⟩ ⟨e,y⟩
  by_cases hc : c = e
  · subst e
    simp only [groups,coordinate,Matrix.of_apply,ite_true,Matrix.sub_apply,
      Matrix.smul_apply,factorOn,damp]
    rw [← Matrix.one_kronecker_one]
    by_cases h : b = 0 <;>
      simp [h,Matrix.kroneckerMap_apply,sub_mul,mul_sub,mul_assoc,mul_left_comm]
  · simp [groups,coordinate,hc]

def funds (K R : ℕ) (u v : Axes k) (η : ℝ) : BankValue k K R :=
  fun D => (track K u v).value D R η

variable [NeZero k] [NeZero K] (S : Setting k K q R) (D : Bank k K)
    (h : D.charge R q q)

include S h in
theorem unaffected (η : ℝ) :
    (Setting.routeB D R).pull 1 (funds K R u v η) =
      (1 : CMatrix (Raw k)) ⊗ₖ funds K R u v η D := by
  rw [Setting.pull_B]
  have hh (b : Bit) :
      Setting.helperB D b (funds K R u v η) =
        mass (successB D.By (some b)) (funds K R u v η D) := by
    refine D.task_pass S.positive _ _ _ (fun c => D.accept_B c b) _ ?_ η
    intro c
    fin_cases b <;> rfl
  simp only [Matrix.one_apply_eq,one_smul,hh,testEffect_one]
  exact S.full_B D h _

theorem helper_selected (a : Tag K) (b : Bit) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    S.helperA D h a (1,b) (funds K R u v η) ≤
      Iso.back (keepRaw (S.matrix D h (helper a 1 b))) (1 - η • coordinate u v b) ⊗ₖ
        funds K R u v η D := by
  rw [← damping, Iso.right_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  exact D.deliver_selected _ c b _ (track K u v) S.radius ha hb (S.accept_A D h a 1 b c) rfl


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
