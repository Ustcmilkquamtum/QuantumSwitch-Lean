import Accuracy.Optimal.Precision.Signed.Expense

/-! # Summing all tests and complements at one private history -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable [NeZero k] [NeZero K] (S : Setting k K q R) (D : Bank k K)
    (h : D.charge R q q) (u v : Axes k)
    {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4)

def normalCost (a : Tag K) (η : ℝ) :=
  mass (S.matrix D h (primary a)) (funds K R u v η D) +
    ∑ r : Bit × Bit, mass (S.matrix D h (helper a r.1 r.2)) (funds K R u v η D)

def actualCost (pick : Bool) (a : Tag K) (γ η : ℝ) :=
  testEffect (S.matrix D h (primary a)) pick (test u v γ) (funds K R u v η D) +
    ∑ r, S.helperA D h a r (funds K R u v η)

def correction (a : Tag K) (γ η : ℝ) :=
  invoice S.G (S.plan D h) S.B a u v γ η

include ha hb

theorem helper_cost (a : Tag K) (r : Bit × Bit) :
    S.helperA D h a r (funds K R u v η) ≤
      mass (S.matrix D h (helper a r.1 r.2)) (funds K R u v η D) :=
  D.task_le S.radius _ _ _ (S.accept_A D h a r.1 r.2) (track K u v) ha hb

theorem inactive (a : Tag K) (γ : ℝ) :
    actualCost S D h u v false a γ η ≤ normalCost S D h u v a η := by
  rw [actualCost,normalCost,skipped]
  exact add_le_add le_rfl (Finset.sum_le_sum fun r _ => helper_cost S D h u v ha hb a r)

theorem active (a : Tag K) (γ : ℝ) :
    actualCost S D h u v true a γ η ≤ normalCost S D h u v a η +
      extend (correction S D h u v a γ η) ⊗ₖ funds K R u v η D := by
  rw [actualCost,normalCost,quad_sum,quad_sum]
  refine (add_le_add le_rfl (add_le_add
    (add_le_add (helper_cost S D h u v ha hb a (0,0)) (helper_cost S D h u v ha hb a (0,1)))
    (add_le_add (helper_selected u v S D h a 0 ha hb) (helper_selected u v S D h a 1 ha hb)))).trans_eq ?_
  rw [add_left_comm (testEffect _ _ _ _),add_left_comm (mass (S.matrix D h (primary a)) _),
    add_assoc (_ + _) (mass (S.matrix D h (primary a)) _ + _)]
  refine congrArg₂ (· + ·) rfl ?_
  exact selected u v (S.matrix D h (primary a)) (S.matrix D h (helper a 1 0))
    (funds K R u v η D) γ η

theorem offers (a : Tag K) (γ : ℝ) :
    (S.routeA D h (picks (some a))).pull (test u v γ) (funds K R u v η) ≤
      ((1 : CMatrix (Raw k)) + extend (correction S D h u v a γ η)) ⊗ₖ funds K R u v η D := by
  rw [Setting.pull_A,test_none,Matrix.add_kronecker,← S.full_A D h]
  simp only [one_smul]
  rw [add_assoc (failEffect _ _)]
  apply add_le_add le_rfl
  change (∑ j, actualCost S D h u v (picks (some a) j) j γ η) ≤
    (∑ j, normalCost S D h u v j η) + _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ (fun j => normalCost S D h u v j η) (Finset.mem_univ a),
    add_right_comm (normalCost _ _ _ _ _ _ _),show picks (some a) a = true by simp [picks]]
  refine add_le_add (active S D h u v ha hb a γ) (Finset.sum_le_sum fun b hba => ?_)
  rw [show picks (some a) b = false by simp [picks,Ne.symm (Finset.mem_erase.mp hba).1]]
  exact inactive S D h u v ha hb b γ


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
