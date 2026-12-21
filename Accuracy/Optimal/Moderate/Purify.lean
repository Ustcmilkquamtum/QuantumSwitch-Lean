import Accuracy.Optimal.Moderate.TangentChange

/-! # Linear purification of the selected physical instrument -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Flow

variable {F G H : Flow M C} {i j : Site n} {p q : Pair k}

variable [NeZero k]

def scanMap (M : Machine k n) (C : Protocol k n) (D : Fin n → Geometry k) (l : List (Fin n)) :
    State C →ₗ[ℂ] (Ensemble.scan M C D l).Slice where
  toFun v := Flow.base M v _
  map_add' u v := by
    induction l with
    | nil =>
      change base M (u + v) (Ensemble.seed M C) =
        base M u (Ensemble.seed M C) + base M v (Ensemble.seed M C)
      funext x
      simp only [base, Ensemble.seed, Pi.add_apply]
      split <;> simp
    | cons s l ih =>
      exact (congrArg ((Ensemble.scan M C D l).passage s (D s)) ih).trans (map_add _ _ _)
  map_smul' a u := by
    induction l with
    | nil =>
      change base M (a • u) (Ensemble.seed M C) = a • base M u (Ensemble.seed M C)
      funext x
      simp only [base, Ensemble.seed, Pi.smul_apply]
      split <;> simp
    | cons s l ih =>
      exact (congrArg ((Ensemble.scan M C D l).passage s (D s)) ih).trans (map_smul _ _ _)

def purify (M : Machine k n) (C : Protocol k n) (D : Fin n → Geometry k) :
    State C →ₗ[ℂ] (finish M C D).Slice :=
  scanMap M C D (Ensemble.chronology n n)

theorem purify_eq (M : Machine k n) (C : Protocol k n) (D : Fin n → Geometry k) (v : State C) :
    purify M C D v = Flow.base M v (finish M C D) := rfl

theorem purify_weight (M : Machine k n) (C : Protocol k n) (D : Fin n → Geometry k) (v : State C) :
    weight (purify M C D v) = weight v := base_weight _ _ le_rfl _

omit [NeZero k] in
theorem at_ext {x y : E.Slice} (h : ∀ F : Flow M C, overlap (F E) x = overlap (F E) y) : x = y := by
  classical
  funext i
  let u : E.Slice := fun j => if i = j then 1 else 0
  have ht := h (update (0 : Flow M C) E u)
  simpa [update_self,u,overlap,ite_mul] using ht

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
