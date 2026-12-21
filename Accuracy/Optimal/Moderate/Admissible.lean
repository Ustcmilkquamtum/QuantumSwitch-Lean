import Accuracy.Optimal.Moderate.Origins

/-!
# Preservation of the admissible private memory

The on-line operations are only required to be isometric on reachable
memory. Each prefix is therefore a simultaneous purification of the
input vector, even when the input is a derivative or an error vector.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared Equiv Function

variable {k n : ℕ} [NeZero k] {X Y : Register} {p : ℝ}
  {C : Comb (Wire k) X Y n} {b : Base (Wire k) (Private k) n}
  [DecidableEq (Space C (Private k) (Fin k))]
  {s t : Fin n} {D : Geometry k} {V : Basis k} {A B : Type}

open scoped Kronecker

variable [Fintype A]

omit [NeZero k] [DecidableEq (Space C (Private k) (Fin k))] in
theorem memory_entry (t : Fin n) (N : CMatrix A) (u : Batch C A)
    (x : Pairs n k) (a : A) :
    entry (stageX t ((1 : CMatrix (Fin k)) ⊗ₖ N) u) x a =
      ∑ i, N a i • entry u x i := by
  rw [stageX_entry,Fintype.sum_prod_type]
  simp [Matrix.one_apply,ite_mul,ite_smul]

omit [DecidableEq (Space C (Private k) (Fin k))] in
theorem readSlot_memory (t s : Fin n) (N : CMatrix A) (u : Batch C A) (D : Geometry k)
    (f : Flag) :
    stageX s ((1 : CMatrix (Fin k)) ⊗ₖ N) (readSlot C s D f u) =
      readSlot C s D f (stageX t ((1 : CMatrix (Fin k)) ⊗ₖ N) u) := by
  funext ⟨x,a,z⟩
  change entry (stageX _ _ _) x a z = entry (readSlot _ _ _ _ _) x a z
  simp only [memory_entry,readSlot_entry,map_sum,map_smul]

namespace Ensemble

variable {M : Machine k n} {E : Ensemble M C}

def Ready (E : Ensemble M C) : Prop :=
  ∀ i t v, stageX t ((1 : CMatrix (Fin k)) ⊗ₖ M.support (E.state i)) (E.vector i v) =
    E.vector i v

omit [DecidableEq (Space C (Private k) (Fin k))] in
theorem seed_ready (M : Machine k n) (C : Comb (Wire k) X Y n) : (seed M C).Ready := by
  intro i t v
  dsimp only [seed]
  rw [M.support_start,one_kronecker_one,stageX_one]

omit [DecidableEq (Space C (Private k) (Fin k))] in
theorem advance_ready (E : Ensemble M C) (s : Fin n) (D : Geometry k) :
    (E.advance s D).Ready := by
  intro i t v
  obtain ⟨j,f,r⟩ := i
  dsimp only [advance]
  have he (z : M.Config) (w : Batch C (M.Memory z)) :
      stageX t ((1 : CMatrix (Fin k)) ⊗ₖ M.support z) w =
      stageX s ((1 : CMatrix (Fin k)) ⊗ₖ M.support z) w := by
    funext ⟨x,a,y⟩
    change entry (stageX _ _ _) x a y = entry (stageX _ _ _) x a y
    rw [memory_entry,memory_entry]
  rw [he,stageX_comp,M.compatible]

omit [DecidableEq (Space C (Private k) (Fin k))] in
theorem scan_ready (M : Machine k n) (C : Comb (Wire k) X Y n) (D : Fin n → Geometry k)
    (l : List (Fin n)) : (scan M C D l).Ready := by
  cases l with
  | nil => exact seed_ready _ _
  | cons t l => exact advance_ready _ _ _

omit [DecidableEq (Space C (Private k) (Fin k))] in
theorem advance_total (hr : E.Ready) (s : Fin n) (D : Geometry k) (v : State C)
    (hv : ∀ i, Vacant s (E.vector i v)) :
    (E.advance s D).total v = E.total v := by
  rw [total,advance_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [advance]
  rw [← (hv i).readMass,← readSlot_sum s D]
  refine Finset.sum_congr rfl fun f _ => ?_
  apply stageX_complete
  rw [M.complete,readSlot_memory s,hr i s v]

omit [DecidableEq (Space C (Private k) (Fin k))] in
theorem run_total (M : Machine k n) (C : Comb (Wire k) X Y n) (D : Fin n → Geometry k)
    {m : ℕ} (hm : m ≤ n) (v : State C) : (run M C D m).total v = weight v := by
  induction m with
  | zero => exact seed_total _ _ _
  | succ m ih =>
    rw [run_succ M C D hm,← ih (Nat.le_of_succ_le hm)]
    exact advance_total (scan_ready _ _ _ _) _ _ _
      (fun i => scan_vacant _ _ _ _ (by rw [mem_chronology]; simp) i v)

end Ensemble


end QuantumSwitch.Accuracy.Optimal.Moderate
