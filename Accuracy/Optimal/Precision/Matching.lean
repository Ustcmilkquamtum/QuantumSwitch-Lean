import Accuracy.Optimal.Precision.Carry
import Accuracy.Optimal.Precision.Submission

/-!
# The matching helper pays for the selected A release

The X helper with the primary matrix has the same mass as the
corresponding test. Its two group decrements add to the full test
increment. Remaining helpers can only decrease the potential.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments Shared Gaussian
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 2048

def watch (K : ℕ) (u : Axes k) : Tilt k K where
  use i := match i with
    | .inl (_,_,b) => decide (b = 0)
    | .inr _ => false
  active i := by
    rcases i with ⟨a,j,b⟩|i
    · exact fun _ => rfl
    · exact fun h => Bool.noConfusion h
  w i := match i with
    | .inl (_,j,_) => u.dir j
    | .inr _ => 0
  unit i := by
    rcases i with ⟨a,j,b⟩|i
    · exact (u.unit j).le
    · exact show lengthSq (0 : Fin k → ℂ) ≤ 1 by simp [lengthSq]

theorem axisEffect_nonneg (u : Axes k) : 0 ≤ axisEffect u := by
  rw [← axisEffect_some,Axes.select_eq]
  exact ((Matrix.posSemidef_self_mul_conjTranspose _).submatrix _).nonneg

theorem axis_complement (u : Axes k) (η : ℝ) :
    groups (fun j => factorOn 0 (damp (u.dir j) η)) = 1 - η • axisEffect u := by
  rw [← groups_id]
  ext ⟨c,x⟩ ⟨e,y⟩
  by_cases hc : c = e
  · subst e
    simp only [groups,axisEffect,Matrix.of_apply,ite_true,Matrix.sub_apply,
      Matrix.smul_apply,factorOn,damp]
    rw [← Matrix.one_kronecker_one]
    simp [Matrix.kroneckerMap_apply,sub_mul,mul_assoc]
  · simp [groups,axisEffect,hc]

theorem choose_damping (u : Axes k) (η : ℝ) (A : CMatrix (Record k)) :
    ∑ c, Iso.back (choosePair c 0 A) ((1 : CMatrix (Fin k)) ⊗ₖ damp (u.dir c) η) =
      Iso.back (keepRaw A) (1 - η • axisEffect u) := by
  simp only [choose_back]
  rw [← Iso.back_sum,sum_diagonal_moves,axis_complement]

theorem match_bound (M : Register) (A : CMatrix (Record k)) (chosen : Bool)
    (u : Axes k) {η : ℝ} (ha : 0 ≤ η) {V : CMatrix M} (hv : 0 ≤ V) :
    Iso.back (primaryTest M A chosen)
        ((1 + η • u.select) ⊗ₖ ((1 : CMatrix (Raw k)) ⊗ₖ V)) +
      (Iso.back (keepRaw A) (1 - η • axisEffect u) ⊗ₖ V) ≤
      ((keepRaw A)ᴴ * keepRaw A) ⊗ₖ V + ((keepRaw A)ᴴ * keepRaw A) ⊗ₖ V := by
  rw [primaryTest_back,shutter_tilt,← Matrix.add_kronecker,← Matrix.add_kronecker,
    ← Iso.back_add,← Iso.back_identity,← Iso.back_add]
  apply Iso.right_mono _ hv
  apply Iso.back_mono
  cases chosen
  · simp only [Bool.false_eq_true,ite_false]
    exact add_le_add le_rfl (sub_le_self _ (smul_nonneg ha (axisEffect_nonneg u)))
  · rw [ite_eq_left (show true = true from rfl)]
    exact le_of_eq (by abel)

namespace Setting

variable [NeZero k] [NeZero K] {q R : ℕ} (S : Setting k K q R)
  (D : Bank k K) (h : D.charge R q q)

def matrix (r : AChoice K) := (S.plan D h).successA S.G S.B r

theorem matching (a : Tag K) (u : Axes k) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    (∑ c, ∑ o : D.Outcome R (aKey a c 0),
      Iso.back (D.deliver (aKey a c 0) c 0 (S.matrix D h (helper a 0 0)) o)
        ((1 : CMatrix (Fin k)) ⊗ₖ (watch K u).value (D.change (aKey a c 0) o) R η)) ≤
      Iso.back (keepRaw (S.matrix D h (primary a))) (1 - η • axisEffect u) ⊗ₖ
        (watch K u).value D R η := by
  rw [← choose_damping, Iso.right_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  exact D.deliver_selected _ c 0 _ (watch K u) S.radius ha hb (S.accept_A D h a 0 0 c) rfl

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
