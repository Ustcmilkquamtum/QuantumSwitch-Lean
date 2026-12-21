import Accuracy.Optimal.Moderate.Flow

/-! # Linear extension from one private prefix to the next -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

def sectorAt (C : Protocol k n) (A : Type) (x : Pairs n k) (a : A) :
    Batch C A →ₗ[ℂ] State C where
  toFun u := entry u x a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem batch_ext {u v : Batch C A} (h : ∀ x a, entry u x a = entry v x a) : u = v :=
  funext fun p => congrFun (h p.1 p.2.1) p.2.2

def applyX (C : Protocol k n) [Fintype A] (s : Fin n)
    (N : Matrix (Fin k × B) (Fin k × A) ℂ) : Batch C A →ₗ[ℂ] Batch C B where
  toFun u := stageX s N u
  map_add' u v := by
    funext p
    simp [stageX,mul_add,Finset.sum_add_distrib]
  map_smul' a u := stageX_smul _ _ _ _

theorem applyX_eq [Fintype A] (s : Fin n)
    (N : Matrix (Fin k × B) (Fin k × A) ℂ) (u : Batch C A) :
    applyX C s N u = stageX s N u := rfl

variable [NeZero k]

def readOp (C : Protocol k n) (A : Type) (s : Fin n) (D : Geometry k) (f : Flag) :
    Module.End ℂ (Batch C A) where
  toFun u := readSlot C s D f u
  map_add' u v := by
    apply batch_ext
    intro x a
    change entry (readSlot _ _ _ _ _) x a =
      entry (readSlot _ _ _ _ u) x a + entry (readSlot _ _ _ _ v) x a
    rw [readSlot_entry,readSlot_entry,readSlot_entry]
    exact map_add _ (entry u _ _) (entry v _ _)
  map_smul' b u := by
    apply batch_ext
    intro x a
    change entry (readSlot _ _ _ _ _) x a = b • entry (readSlot _ _ _ _ u) x a
    rw [readSlot_entry,readSlot_entry]
    exact map_smul _ b (entry u _ _)

namespace Ensemble

def passage (E : Ensemble M C) (s : Fin n) (D : Geometry k) :
    E.Slice →ₗ[ℂ] (E.advance s D).Slice where
  toFun u x := applyX C s (M.op (E.state x.1.1) s x.1.2.1 x.1.2.2)
    (readOp C _ s D x.1.2.1 (E.part x.1.1 u)) x.2
  map_add' u v := by funext x; simp only [map_add,Pi.add_apply]
  map_smul' a v := by funext x; simp only [map_smul,RingHom.id_apply,Pi.smul_apply]

theorem part_passage (E : Ensemble M C) (s : Fin n) (D : Geometry k)
    (u : E.Slice) (i : E.Index) (f : Flag) (r : M.Outcome (E.state i) s f) :
    (E.advance s D).part ⟨i,f,r⟩ (E.passage s D u) =
      stageX s (M.op (E.state i) s f r) (readSlot C s D f (E.part i u)) := rfl

def good (E : Ensemble M C) (s : Fin n) : Submodule ℂ E.Slice where
  carrier := {u | ∀ i, Vacant s (E.part i u) ∧
    applyX C s ((1 : CMatrix (Fin k)) ⊗ₖ M.support (E.state i)) (E.part i u) = E.part i u}
  zero_mem' i := by
    simp only [map_zero,and_true]
    exact fun _ _ _ => rfl
  add_mem' {u v} hu hv i := by
    rw [map_add,map_add,(hu i).2,(hv i).2]
    exact ⟨fun x hx a => show entry (E.part i u) x a + entry (E.part i v) x a = 0 from
      by rw [(hu i).1 x hx a,(hv i).1 x hx a,add_zero],rfl⟩
  smul_mem' b u hu i := by
    rw [map_smul,map_smul,(hu i).2]
    exact ⟨fun x hx a => show b • entry (E.part i u) x a = 0 from
      by rw [(hu i).1 x hx a,smul_zero],rfl⟩

set_option maxHeartbeats 650000 in
theorem pass_weight (D : Geometry k) {u : E.Slice} (hu : u ∈ E.good s) :
    weight (E.passage s D u) = weight u := by
  rw [split_weight,advance_sum,split_weight]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ f, ∑ r : M.Outcome (E.state i) s f,
    weight (stageX s (M.op (E.state i) s f r) (readSlot C s D f (E.part i u))) = weight (E.part i u)
  rw [← (hu i).1.readMass,← readSlot_sum s D]
  refine Finset.sum_congr rfl fun f _ => ?_
  apply stageX_complete
  rw [M.complete,readSlot_memory s]
  exact congrArg (readSlot C s D f) (hu i).2

end Ensemble

end QuantumSwitch.Accuracy.Optimal.Moderate
