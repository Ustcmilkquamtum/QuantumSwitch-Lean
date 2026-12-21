import Accuracy.Optimal.Moderate.Twins
import Accuracy.Optimal.Moderate.Coherence

/-! # A substitution at a specified time with all earlier controls in place -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

variable {b : Base (Wire k) (Private k) n} {K : Oracle k}
  {u v : State C} {D : Fin n → Geometry k}

namespace Flow

variable [NeZero k] {F G H I : Flow M C}

structure Matched (D : Fin n → Geometry k) (b : Base (Wire k) (Private k) n)
    (s : Fin n) (K : Oracle k) (F G : Flow M C) : Prop where
  left : F ∈ coherent M C D s.val
  right : G ∈ coherent M C D s.val
  pair : let E := Ensemble.run M C D s.val
         ∀ i, Twins b s K (E.part i (F E)) (E.part i (G E))

abbrev Early (D : Fin n → Geometry k) (b : Base (Wire k) (Private k) n)
    (s : Fin n) (F : Flow M C) : Prop := Matched D b s (b.family s) F F

namespace Matched

theorem base (M : Machine k n) (D : Fin n → Geometry k)
    (h : (u,v) ∈ replacement C (Fin k) b s K) :
    Matched D b s K (Flow.base M u) (Flow.base M v) :=
  ⟨base_coherent _ _ _ _,base_coherent _ _ _ _,
    Twins.scan M D h (Ensemble.chronology n s.val) (fun _ ht =>
      (Ensemble.mem_chronology _ _).mp ht)⟩

theorem ordinary (M : Machine k n) (D : Fin n → Geometry k)
    (h : v ∈ sector C (Fin k) (b.before s.val)) : Early D b s (Flow.base M v) := by
  have e := replaceMap_mem h (b.family s)
  rw [replace_ordinary h] at e
  exact base _ _ e

theorem add (h : Matched D b s K F G) (e : Matched D b s K H I) :
    Matched D b s K (F+H) (G+I) := by
  refine ⟨Submodule.add_mem _ h.left e.left,Submodule.add_mem _ h.right e.right,?_⟩
  intro E i x a
  simp only [Pi.add_apply,map_add]
  exact Submodule.add_mem _ (h.pair i x a) (e.pair i x a)

theorem smul (h : Matched D b s K F G) (a : ℂ) :
    Matched D b s K (a • F) (a • G) := by
  refine ⟨Submodule.smul_mem _ _ h.left,Submodule.smul_mem _ _ h.right,?_⟩
  intro E i x j
  simp only [Pi.smul_apply,map_smul]
  exact Submodule.smul_mem _ a (h.pair i x j)

theorem sub (h : Matched D b s K F G) (e : Matched D b s K H I) :
    Matched D b s K (F-H) (G-I) := by
  simpa only [neg_smul,one_smul,sub_eq_add_neg] using h.add (e.smul (-1))

theorem zero : Matched D b s K (0 : Flow M C) 0 := by
  refine ⟨Submodule.zero_mem _,Submodule.zero_mem _,?_⟩
  intro E i x a
  simp only [Pi.zero_apply,map_zero]
  exact Submodule.zero_mem _

theorem sum {L : Type} (J : Finset L) {U V : L → Flow M C}
    (h : ∀ j ∈ J, Matched D b s K (U j) (V j)) :
    Matched D b s K (∑ j ∈ J, U j) (∑ j ∈ J, V j) := by
  classical
  induction J using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem orthogonal (h : Matched D b s K F G) (e : Early D b s H)
    (hz : innerStep (b.family s) K = 0) (hm : s.val ≤ m) (hn : m ≤ n) :
    let E := Ensemble.run M C D m
    overlap (H E) (F E) = 0 := by
  dsimp only
  rw [suffix e.left h.left hm hn,Ensemble.split_pair]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sheet_overlap]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [overlap,Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun a _ => Base.before_last
    ((e.pair i).before x a) (replacement_last (h.pair i x a) hz)

end Matched

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
