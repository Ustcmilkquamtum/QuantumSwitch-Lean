import Accuracy.Optimal.Shared.Good.Tilt

/-! # Payment of A-X, A-Y and B-Y tests by their matching helpers -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision

variable {K R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
  (D : Bank k K) (hd : D.charge R q q)
  {v : Fin k → ℂ} (hv : weight v = 1)
  {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4)

abbrev value (K R : ℕ) (v : Fin k → ℂ) (hv : weight v = 1) (η : ℝ) : BankValue k K R :=
  fun B => (allPools K v hv).value B R η

include S ha hb

theorem payment (i : Bit → Key K) (b : Bit) (A : CMatrix (Record k))
    (h : ∀ c, Accepted ((D (i c)).active (shrinks (i c))) c b A)
    (hu : ∀ c, shrinks (i c)) :
    D.task i b A (value K R v hv η) ≤
      Iso.back (keepRaw A) (1 - η • measureCell b v) ⊗ₖ value K R v hv η D := by
  rw [← choose_drop, Iso.right_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  exact D.deliver_selected _ c b _ (allPools K v hv) S.radius ha hb (h c) (hu c)

theorem pay_A (b : Bit) (a : Tag K) (picked : Bool) :
    testEffect (S.matrix D hd (primary a)) picked (test b v η) (value K R v hv η D) +
      (∑ r, S.helperA D hd a r (value K R v hv η)) ≤
      mass (S.matrix D hd (primary a)) (value K R v hv η D) +
        ∑ r : Bit × Bit, mass (S.matrix D hd (helper a r.1 r.2)) (value K R v hv η D) := by
  refine match_one (0,b) ?_ ?_
  · refine (add_le_add le_rfl (payment S D hv ha hb (fun c => aKey a c b) b
      (S.matrix D hd (helper a 0 b)) (S.accept_A D hd a 0 b) (fun _ => rfl))).trans ?_
    exact matching (D.bundle R) (S.matrix D hd (primary a)) picked b hv ha
      (zero_le_one.trans ((allPools K v hv).lower D S.positive ha hb))
  · intro r
    exact D.task_le S.radius _ _ _ (S.accept_A D hd a r.1 r.2) (allPools K v hv) ha hb

theorem route_A (b : Bit) (pick : Tag K → Bool) :
    (S.routeA D hd pick).pull (test b v η) (value K R v hv η) ≤
      (1 : CMatrix (Raw k)) ⊗ₖ value K R v hv η D := by
  rw [Setting.pull_A,← S.full_A D hd,test_none]
  simp only [one_smul]
  exact add_le_add le_rfl (Finset.sum_le_sum fun a _ => pay_A S D hd hv ha hb b a (pick a))

include hd in
theorem route_B :
    (Setting.routeB D R).pull (test 1 v η) (value K R v hv η) ≤
      (1 : CMatrix (Raw k)) ⊗ₖ value K R v hv η D := by
  rw [Setting.pull_B,← S.full_B D hd,test_none]
  simp only [one_smul]
  refine add_le_add le_rfl (match_one 1 ?_ ?_)
  · refine (add_le_add le_rfl (payment S D hv ha hb (fun c => bKey K c 1) 1
      (successB D.By (some 1)) (fun c => D.accept_B c 1) (fun _ => rfl))).trans ?_
    exact matching (D.bundle R) (successB D.By none) true 1 hv ha
      (zero_le_one.trans ((allPools K v hv).lower D S.positive ha hb))
  · intro b
    exact D.task_le S.radius _ _ _ (fun c => D.accept_B c b) (allPools K v hv) ha hb

end QuantumSwitch.Accuracy.Optimal.Shared.Good
