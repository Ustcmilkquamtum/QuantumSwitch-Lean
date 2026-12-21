import Accuracy.Optimal.Precision.RouteValid

/-!
# A selected A letter obeys the tilt inequality
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments Shared Gaussian
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 32768

theorem match_one {I T : Type} [Fintype I] [DecidableEq I]
    [Fintype T] [DecidableEq T] (j : I) {B C : CMatrix T} {f g : I → CMatrix T}
    (ha : B + f j ≤ C + g j) (hb : ∀ i, f i ≤ g i) :
    B + ∑ i, f i ≤ C + ∑ i, g i := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ j),
    ← Finset.add_sum_erase _ g (Finset.mem_univ j),← add_assoc,← add_assoc]
  exact add_le_add ha (Finset.sum_le_sum fun i _ => hb i)

namespace Setting

variable [NeZero k] [NeZero K] {q R : ℕ} (S : Setting k K q R)
  (D : Bank k K) (h : D.charge R q q)
  (u : Axes k) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4)

include ha hb

theorem offer (a : Tag K) (picked : Bool) :
    testEffect (S.matrix D h (primary a)) picked (1 + η • u.select)
      ((watch K u).value D R η) +
      (∑ r, S.helperA D h a r (fun E => (watch K u).value E R η)) ≤
    mass (S.matrix D h (primary a)) ((watch K u).value D R η) +
      ∑ r : Bit × Bit,
        mass (S.matrix D h (helper a r.1 r.2)) ((watch K u).value D R η) := by
  refine match_one (0,0) ?_ ?_
  · refine (add_le_add le_rfl (S.matching D h a u ha hb)).trans ?_
    have ht := match_bound (D.bundle R) (S.matrix D h (primary a)) picked u ha
      (zero_le_one.trans ((watch K u).lower D S.positive ha hb))
    rw [primaryTest_back] at ht
    exact ht
  · intro r
    exact D.task_le S.radius _ _ _ (S.accept_A D h a r.1 r.2) _ ha hb

theorem tilted_A (pick : Tag K → Bool) :
    (S.routeA D h pick).pull (1 + η • u.select) (fun E => (watch K u).value E R η) ≤
      (1 : CMatrix (Raw k)) ⊗ₖ (watch K u).value D R η := by
  have he : ((1 : CMatrix (Release k)) + η • u.select) none none = 1 := by
    simp [axisEffect_none]
  rw [pull_A,← S.full_A D h,he]
  simp only [one_smul]
  exact add_le_add le_rfl (Finset.sum_le_sum fun a _ => S.offer D h u ha hb a (pick a))

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
