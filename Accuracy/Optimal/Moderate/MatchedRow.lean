import Accuracy.Optimal.Moderate.Matched

/-! # A physical row estimate with all past control operations in place -/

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

def view (E : Ensemble M C) (i : E.Index) (x : Pairs n k)
    (a : M.Memory (E.state i)) : Flow M C →ₗ[ℂ] State C :=
  (sectorAt C _ x a).comp ((E.part i).comp (see E))

omit [NeZero k] in
theorem view_weight (E : Ensemble M C) (F : Flow M C) :
    weight (F E) = ∑ i, ∑ x, ∑ a, weight (view E i x a F) := by
  rw [E.split_weight]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sheet_weight]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

theorem Matched.row {L : Type} [Fintype L] [DecidableEq L] {W : L → Oracle k}
    {U V : L → Flow M C} {a : ℝ}
    (hu : ∀ l, Matched D b s (W l) (U l) (V l)) (ha : Bound a (rowTable (T := Wire k) W))
    (hm : s.val ≤ m) (hn : m ≤ n) :
    let E := Ensemble.run M C D m
    weight (∑ l, U l E) ≤ a * ∑ l, weight (V l E) := by
  intro E
  let P := Ensemble.run M C D s.val
  have h : (∑ l, U l) ∈ coherent M C D s.val :=
    Submodule.sum_mem _ (fun i _ => (hu i).left)
  have h' (l : L) : weight (V l E) = weight (V l P) := suffix_weight (hu l).right hm hn
  have he : weight (∑ l, U l E) = weight ((∑ l, U l) P) := by
    simpa only [Finset.sum_apply] using suffix_weight h hm hn
  rw [he]
  simp only [h',view_weight,map_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset L)),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset L)),Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset L)),Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact row_estimate ha (s := s) (b := b)
    (u := fun l => view P i x j (U l)) (v := fun l => view P i x j (V l))
    (fun l => (hu l).pair i x j)

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
