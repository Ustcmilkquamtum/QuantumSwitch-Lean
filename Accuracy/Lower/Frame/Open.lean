import Accuracy.Lower.Frame.Transfer

/-!
# The earlier transfer with the middle block indices retained

Summing over the outgoing X index costs k. The incoming Y endpoint
can be kept as a spectator test, giving the sharper estimate when
its one-site partial trace is small.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped Kronecker

variable {k : ℕ} {R S : Type} [Fintype R] [Fintype S] {a : ℝ}

/-- Unnormalized earlier transfer, restricted to the active rows. -/
def openRaw (I : Finset (Pair k)) (B : Matrix (S × Fin k) (R × Fin k) ℂ) :
    Matrix (Block k S × Pair k) (R × Pair k) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 ∈ I ∧ p.1.1.1 = p.2.1 ∧ p.1.1.2 = q.2.1 then
      B (p.1.2,p.2.2) (q.1,q.2.2) else 0

def fixedX (v : R × Pair k → ℂ) (x : Fin k) (u : R × Fin k) : ℂ := v (u.1,x,u.2)

omit [Fintype S] in
theorem open_apply (I : Finset (Pair k)) (B : Matrix (S × Fin k) (R × Fin k) ℂ)
    (v : R × Pair k → ℂ) (p : Pair k) (s : S) (x i : Fin k) :
    (openRaw I B *ᵥ v) ((p,s),x,i) = if p ∈ I ∧ p.1 = x then
      (B *ᵥ fixedX v p.2) (s,i) else 0 := by
  by_cases hp : p ∈ I <;> by_cases hx : p.1 = x <;>
    simp [openRaw, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, fixedX, hp, hx, ite_mul]

theorem fixedX_weight (v : R × Pair k → ℂ) : (∑ x, weight (fixedX v x)) = weight v := by
  rw [weight_prod v]
  simp only [fixedX, weight, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem core_side (B : Matrix (S × Fin k) (R × Fin k) ℂ) (v : R × Pair k → ℂ) :
    weight (core false (side B) *ᵥ v) = ∑ x, weight (B *ᵥ fixedX v x) := by
  rw [weight_prod_right]
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg weight
  funext u
  simp [core, axis, side, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, fixedX, ite_mul]

theorem core_side_bound {B : Matrix (S × Fin k) (R × Fin k) ℂ} (hb : Bound a B) :
    Bound a (core false (side B)) := by
  intro v
  rw [core_side, ← fixedX_weight v, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => hb _

theorem open_score (I : Finset (Pair k)) (B : Matrix (S × Fin k) (R × Fin k) ℂ)
    (v : R × Pair k → ℂ) :
    weight (openRaw I B *ᵥ v) ≤ (k : ℝ) * weight (core false (side B) *ᵥ v) := by
  let f : (Pair k × Fin k × S × Fin k) ≃ (Block k S × Pair k) :=
    { toFun := fun p => ((p.1,p.2.2.1),p.2.1,p.2.2.2)
      invFun := fun z => (z.1.1,z.2.1,z.1.2,z.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← weight_reindex f, weight_prod, core_side]
  calc
    _ ≤ ∑ p : Pair k, weight (B *ᵥ fixedX v p.2) := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p ∈ I
      · have he : (fun y => (openRaw I B *ᵥ v) (f (p,y))) =
            fun y => if p.1 = y.1 then (B *ᵥ fixedX v p.2) y.2 else 0 := by
          funext y
          simp [f, open_apply, hp]
        rw [he]
        simp [weight, Fintype.sum_prod_type, apply_ite (‖·‖), ite_pow]
      · have he : (fun y => (openRaw I B *ᵥ v) (f (p,y))) = 0 := by
          funext y
          simp [f, open_apply, hp]
        rw [he, weight_zero]
        exact weight_nonneg _
    _ = _ := by rw [Fintype.sum_prod_type]; simp

namespace Geometry

variable [DecidableEq R] [DecidableEq S]

def opening (G : Geometry k) (c d : Bit) (I : Finset (Pair k))
    (B : Matrix (S × Fin k) (R × Fin k) ℂ) :
    Matrix (Block k S × Private k) (R × Private k) ℂ :=
  G.directed c d (openRaw I B)

theorem opening_score (G : Geometry k) (c d : Bit) (I : Finset (Pair k))
    (B : Matrix (S × Fin k) (R × Fin k) ℂ) (v : R × Private k → ℂ) :
    weight (G.opening c d I B *ᵥ v) ≤
      4 * (k : ℝ) * weight (G.filterTest d false (side B) *ᵥ v) := by
  rw [opening, directed, filter_factor, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, iso_weight (iso_tensor (iso_id _) (store_iso k))]
  exact (((G.decode_bound c).adjoint (by norm_num)).tensor_left _).trans
    ((mul_le_mul_of_nonneg_left (open_score _ _ _) (by norm_num : (0 : ℝ) ≤ 4)).trans
      (le_of_eq (mul_assoc _ _ _).symm))

theorem opening_bound (G : Geometry k) (c d : Bit) (I : Finset (Pair k))
    {B : Matrix (S × Fin k) (R × Fin k) ℂ} (hb : Bound a B) (ha : 0 ≤ a) :
    Bound (16 * (k : ℝ) * a) (G.opening c d I B) := by
  intro v
  refine (G.opening_score c d I B v).trans ?_
  rw [filter_factor, ← Matrix.mulVec_mulVec, iso_weight (iso_tensor (iso_id _) (store_iso k))]
  have h := (G.decode_bound d).tensor_left.comp (core_side_bound hb) ha v
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * (k : ℝ))).trans (le_of_eq (by ring))

theorem opening_touch {T X Y : Register} {n : ℕ} {C : Comb T X Y n}
    (G : Geometry k) (c d : Bit) (I : Finset (Pair k))
    (B : Matrix (S × Fin k) (R × Fin k) ℂ) (s : Fin n) (v : Space C (Private k) R → ℂ) :
    weight (touch C s (G.opening c d I B) v) ≤
      4 * (k : ℝ) * weight (touch C s (G.filterTest d false (side B)) v) := by
  rw [split_weight s, split_weight s (touch C s (G.filterTest d false (side B)) v), Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => by
    rw [touch_record, touch_record]
    exact G.opening_score c d I B _

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
