import Accuracy.Lower.Frame.Spectator
import Accuracy.Lower.Frame.MatrixBounds

/-!
# Linear maps on the visible output

All private marks, including those coupled to the reference, commute
with a linear operation on the visible output.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix

variable {T X Y : Register} {n : ℕ} {E R S : Type} [Fintype E] [Fintype R] [Fintype S]
  {C : Comb T X Y n}

def outMap (C : Comb T X Y n) (E R : Type) (M : CMatrix Y) :
    (Space C E R → ℂ) →ₗ[ℂ] (Space C E R → ℂ) where
  toFun v z := ∑ y, M z.2.2.2 y * v (z.1,z.2.1,z.2.2.1,y)
  map_add' u v := by funext z; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by funext z; simp [Finset.mul_sum, mul_left_comm]

omit [Fintype E] [Fintype R] in
theorem outMap_apply (M : CMatrix Y) (v : Space C E R → ℂ) (r : R) (h : Fin n → E)
    (a : C.env) (y : Y) : outMap C E R M v (r,h,a,y) = ∑ x, M y x * v (r,h,a,x) := rfl

omit [Fintype E] [Fintype R] in
theorem outMap_comp (M N : CMatrix Y) (v : Space C E R → ℂ) :
    outMap C E R M (outMap C E R N v) = outMap C E R (M * N) v := by
  funext ⟨r,h,a,y⟩
  exact congrFun (Matrix.mulVec_mulVec (fun i => v (r,h,a,i)) M N) y

omit [Fintype E] [Fintype R] in
@[simp] theorem outMap_one (v : Space C E R → ℂ) :
    outMap C E R 1 v = v := by
  funext ⟨r,h,a,y⟩
  simp [outMap_apply, Matrix.one_apply, ite_mul]

omit [Fintype E] [Fintype R] in
@[simp] theorem outMap_zero (v : Space C E R → ℂ) :
    outMap C E R 0 v = 0 := by
  funext ⟨r,h,a,y⟩
  simp [outMap_apply]

omit [Fintype S] in
theorem outMap_touch (M : CMatrix Y) (s : Fin n) (N : Matrix (S × E) (R × E) ℂ)
    (v : Space C E R → ℂ) :
    outMap C E S M (touch C s N v) = touch C s N (outMap C E R M v) := by
  funext ⟨a,h,u,y⟩
  simp only [outMap_apply, touch_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype E] [Fintype S] in
theorem outMap_ref (M : CMatrix Y) (N : Matrix S R ℂ) (v : Space C E R → ℂ) :
    outMap C E S M (refMap C E N v) = refMap C E N (outMap C E R M v) := by
  funext ⟨a,h,u,y⟩
  simp only [outMap_apply, refMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem outMap_pair (M : CMatrix Y) (u v : Space C E R → ℂ) :
    overlap u (outMap C E R M v) = overlap (outMap C E R Mᴴ u) v := by
  simp only [overlap, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro a _
  exact adjoint_pair M (fun y => u (r,h,a,y)) (fun y => v (r,h,a,y))

theorem outMap_bound {M : CMatrix Y} {a : ℝ} (h : Bound a M) (v : Space C E R → ℂ) :
    weight (outMap C E R M v) ≤ a * weight v := by
  simp only [weight, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun x _ =>
    by rw [← Finset.mul_sum]; exact h (fun y => v (r,q,x,y))

omit [Fintype E] [Fintype S] in
theorem ref_apply (B : Matrix S R ℂ) (v : Space C E R → ℂ) (a : S)
    (p : (Fin n → E) × C.env × Y) :
    refMap C E B v (a,p) = ∑ r, B a r * v (r,p) := rfl

theorem ref_pair (M : Matrix S R ℂ) (u : Space C E S → ℂ) (v : Space C E R → ℂ) :
    overlap u (refMap C E M v) = overlap (refMap C E Mᴴ u) v := by
  have he {A : Type} [Fintype A] (u v : Space C E A → ℂ) :
      overlap u v = ∑ p, overlap (fun r => u (r,p)) (fun r => v (r,p)) := by
    unfold overlap
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [he, he (refMap _ _ _ _)]
  exact Finset.sum_congr rfl fun p _ => adjoint_pair M (fun r => u (r,p)) (fun r => v (r,p))

end QuantumSwitch.Accuracy.Lower.Frame
