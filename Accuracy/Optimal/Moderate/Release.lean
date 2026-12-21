import Accuracy.Optimal.Moderate.StageX

/-!
# Releasing a selected pair from the private record

Each table cell is an arbitrary past vector of the circuit, with a
separate memory label. The total bound is subnormalized and the trace
law holds before or after applying any further operation on X and memory.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared Equiv Function

variable {k n : ℕ} [NeZero k] {X Y : Register} {p : ℝ}
  {C : Comb (Wire k) X Y n} {b : Base (Wire k) (Private k) n}
  {s t : Fin n} {D : Geometry k} {V : Basis k} {A B : Type}

abbrev Batch (C : Comb (Wire k) X Y n) (A : Type) :=
  Table n k (A × Space C (Private k) (Fin k))

def Before (b : Base (Wire k) (Private k) n) (t : Fin n) (u : Batch C A) : Prop :=
  ∀ x a, entry u x a ∈ sector C (Fin k) (b.before t.val)

def release (C : Comb (Wire k) X Y n) (s : Fin n) (D : Geometry k) (d : Bit)
    (u : Batch C A) : Batch C A :=
  fun p => resolve C s D d (p.1 s) (entry u (update p.1 s 0) p.2.1) p.2.2

theorem release_entry (s : Fin n) (D : Geometry k) (d : Bit) (u : Batch C A)
    (x : Pairs n k) (a : A) :
    entry (release C s D d u) x a =
      resolve C s D d (x s) (entry u (update x s 0) a) := rfl

variable {u : Batch C A}

theorem Before.trace (hp : 0 ≤ p) (hb : b.family s = query D.L p V)
    (hu : Before b s u) (d : Bit) : TraceLaw s (release C s D d u) := by
  intro x y a f i j l m z
  simp only [release_entry,update_idem,update_self]
  exact resolve_overlap hp hb (hu _ a) (hu _ f) d i j l m z

theorem Before.release (hu : Before b t u) (hs : s < t) (D : Geometry k) (d : Bit) :
    Before b t (Moderate.release C s D d u) :=
  by
  intro x a
  rw [release_entry]
  exact recordOp_before (b := b) hs (collapse D d (x s)) (hu (update x s 0) a)

variable [Fintype A]

omit [NeZero k] in
theorem Before.stageX (hu : Before b t u) (s : Fin n) (M : Matrix (Fin k × B) (Fin k × A) ℂ) :
    Before b t (Moderate.stageX s M u) := by
  intro x a
  rw [stageX_entry]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu _ _)

theorem Before.release_weight (hp : 0 ≤ p) (hb : b.family s = query D.L p V)
    (hu : Before b s u) (d : Bit) :
    weight (Moderate.release C s D d u) ≤ rate p d * weight u := by
  have h (v : Batch C A) :
      weight v = ∑ h : ExceptAt s (Pair k), ∑ a, ∑ i, weight (entry v (fill s i h) a) := by
    rw [sheet_weight,sum_fill s]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Fintype.sum_prod_type _)
  rw [h,h u]
  simp only [Finset.mul_sum,release_entry,fill_self,update_fill]
  refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun a _ => ?_
  exact (resolve_sum hp hb (hu (fill s 0 h) a) d).trans
    (Finset.single_le_sum (f := fun i => rate p d * weight (entry u (fill s i h) a))
      (fun _ _ => mul_nonneg (rate_nonneg hp d) (weight_nonneg _)) (Finset.mem_univ 0))


end QuantumSwitch.Accuracy.Optimal.Moderate
