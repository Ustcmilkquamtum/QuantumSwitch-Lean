import Accuracy.Optimal.Moderate.XBound

/-!
# Simultaneous vectors on all private histories

The same expression in the released coordinates can be evaluated at
any prefix. A linear map at a fixed history acts on the corresponding
batch alone. The inner product sums all histories without normalization.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Ensemble

abbrev Point (E : Ensemble M C) := Σ i : E.Index,
  Pairs n k × M.Memory (E.state i) × Space C (Private k) (Fin k)

abbrev Slice (E : Ensemble M C) := E.Point → ℂ

def part (E : Ensemble M C) (i : E.Index) :
    E.Slice →ₗ[ℂ] Batch C (M.Memory (E.state i)) where
  toFun F x := F ⟨i,x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem split_pair (E : Ensemble M C) (u v : E.Slice) :
    overlap u v = ∑ i, overlap (E.part i u) (E.part i v) :=
  Fintype.sum_sigma _

theorem split_weight (E : Ensemble M C) (u : E.Slice) :
    weight u = ∑ i, weight (E.part i u) := Fintype.sum_sigma _

theorem point_ext {u v : E.Slice} (h : ∀ i, E.part i u = E.part i v) : u = v :=
  funext fun x => congrFun (h x.1) x.2

def combine (E : Ensemble M C)
    (L : ∀ i, Module.End ℂ (Batch C (M.Memory (E.state i)))) :
    Module.End ℂ E.Slice where
  toFun u x := L x.1 (E.part x.1 u) x.2
  map_add' u v := by funext x; simp only [map_add,Pi.add_apply]
  map_smul' a v := by funext x; simp only [map_smul,RingHom.id_apply,Pi.smul_apply]

theorem part_combine (E : Ensemble M C)
    (L : ∀ i, Module.End ℂ (Batch C (M.Memory (E.state i)))) (i : E.Index)
    (u : E.Slice) : E.part i (E.combine L u) = L i (E.part i u) := rfl

end Ensemble

abbrev Flow (M : Machine k n) (C : Protocol k n) :=
  ∀ E : Ensemble M C, E.Slice

namespace Flow

def base (M : Machine k n) (v : State C) : Flow M C :=
  fun E x => E.vector x.1 v x.2

theorem part_base (M : Machine k n) (v : State C) (E : Ensemble M C) (i : E.Index) :
    E.part i (base M v E) = E.vector i v := rfl

def act (L : ∀ E : Ensemble M C, ∀ i, Module.End ℂ (Batch C (M.Memory (E.state i)))) :
    Module.End ℂ (Flow M C) where
  toFun u E := E.combine (L E) (u E)
  map_add' u v := by funext E; simp only [Pi.add_apply,map_add]
  map_smul' a v := by funext E; simp only [Pi.smul_apply,map_smul,RingHom.id_apply]

theorem part_act
    (L : ∀ E : Ensemble M C, ∀ i, Module.End ℂ (Batch C (M.Memory (E.state i))))
    (E : Ensemble M C) (i : E.Index) (F : Flow M C) :
    E.part i ((act L F) E) = L E i (E.part i (F E)) := rfl

def see (E : Ensemble M C) : Flow M C →ₗ[ℂ] E.Slice where
  toFun F := F E
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem see_apply (E : Ensemble M C) (F : Flow M C) : see E F = F E := rfl

variable [NeZero k]

theorem base_weight (M : Machine k n) (D : Fin n → Geometry k) (hm : m ≤ n)
    (v : State C) : weight (base M v (Ensemble.run M C D m)) = weight v := by
  rw [Ensemble.split_weight]
  exact Ensemble.run_total _ _ _ hm _

omit [NeZero k] in
theorem by_parts (E : Ensemble M C) (F G : Flow M C)
    (h : ∀ i, E.part i (F E) = E.part i (G E)) : F E = G E :=
  Ensemble.point_ext h

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
