import Accuracy.Lower.Frame.Rows
import Accuracy.Lower.Frame.Projection
import Accuracy.Lower.Frame.Filter
import Accuracy.Lower.Frame.Fresh

/-!
# Row norm of the horizontal derivative

For each incoming x, varying the frame produces an orthonormal family
indexed by (i,j). The multiplicative cost is the Bell normalization.
The projection is applied jointly to all directions before the norm.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Kronecker

variable {k : ℕ}

def restrictStage (d : Bit) (v : Pair k × Target k → ℂ) : Pair k × Fin k → ℂ :=
  fun p => v (p.1,1,d,p.2)

theorem restrict_stage_le (d : Bit) (v : Pair k × Target k → ℂ) :
    weight (restrictStage d v) ≤ weight v := by
  rw [weight_prod, weight_prod v]
  apply Finset.sum_le_sum
  intro l _
  rw [weight_prod (fun y => v (l,y))]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => weight (fun y => v (l,i,y)))
    (fun _ _ => weight_nonneg _) (Finset.mem_univ 1))
  rw [weight_prod (fun y => v (l,1,y))]
  exact Finset.single_le_sum (f := fun i => weight (fun y => v (l,1,i,y)))
    (fun _ _ => weight_nonneg _) (Finset.mem_univ d)

namespace Geometry

def emit (G : Geometry k) (V : Basis k) (c d : Bit) :
    Matrix (Private k × Target k) (Pair k × Fin k) ℂ :=
  Matrix.of fun p q => out V c q.1.1 p.2 * left (G.recVec d q.2 q.1.2) p.1

theorem emit_iso (G : Geometry k) (V : Basis k) (c d : Bit) :
    (G.emit V c d)ᴴ * G.emit V c d = 1 := by
  ext ⟨⟨i,j⟩,x⟩ ⟨⟨a,b⟩,y⟩
  have key : ((G.emit V c d)ᴴ * G.emit V c d) ((i,j),x) ((a,b),y) =
      overlap (left (B := Record k) (G.recVec d x j)) (left (G.recVec d y b)) *
      overlap (out V c i) (out V c a) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, overlap, overlap, Finset.sum_mul]
    simp only [Matrix.conjTranspose_apply, show ∀ z : ℂ, star z = conj z from fun _ => rfl,
      emit, Matrix.of_apply, map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [key, left_pair, rec_same, out_pair, Matrix.one_apply]
  simp only [Prod.mk.injEq, true_and]
  split_ifs <;> simp_all

theorem row_apply (G : Geometry k) (V : Basis k) (c d : Bit) (P : CMatrix (Pair k))
    (v : Pair k × Target k → ℂ) :
    rowTable (T := Wire k) (G.vary V c d P) *ᵥ v =
      bell k • ((G.emit V c d) *ᵥ ((P ⊗ₖ (1 : CMatrix (Fin k))) *ᵥ restrictStage d v)) := by
  funext z
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, rowTable, Matrix.of_apply, vary, Finset.sum_apply,
    Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, slope, smul_eq_mul, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, restrictStage, emit, Finset.sum_mul, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  have hc (l : Pair k) : (∑ t : Target k, ∑ r,
      P r l * (if t.1 = 1 ∧ d = t.2.1 then bell k *
        (out V c r.1 z.2 * left (G.recVec d t.2.2 r.2) z.1) else 0) * v (l,t)) =
      ∑ x : Fin k, ∑ r, P r l * (bell k *
        (out V c r.1 z.2 * left (G.recVec d x r.2) z.1)) * v (l,1,d,x) := by
    simp [Fintype.sum_prod_type, ite_and, mul_ite, ite_mul]
  simp_rw [hc]
  conv => rhs; rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro x _
  conv => rhs; rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  simp [mul_ite, ite_mul, mul_left_comm, mul_comm]

theorem row_bound (G : Geometry k) (V : Basis k) (c d : Bit) {P : CMatrix (Pair k)}
    (h : Bound 1 P) :
    Bound (k : ℝ)⁻¹ (rowTable (T := Wire k) (G.vary V c d P)) := by
  intro v
  rw [G.row_apply V c d P v, weight_scale, iso_weight (G.emit_iso V c d), bell_norm_sq]
  exact mul_le_mul_of_nonneg_left
    ((h.tensor_right (restrictStage d v)).trans
      (by rw [one_mul]; exact restrict_stage_le d v)) (by positivity)

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
