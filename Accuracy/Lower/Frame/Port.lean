import Accuracy.Lower.Frame.Touch

/-!
# Simultaneous private-record tests

A matrix C extracts a colour and a k-dimensional register from one
private record while retaining an arbitrary residual coordinate.
Contract the extracted index with a common spectator. For distinct
slots, composing one such contraction with the other's adjoint is
equivalent to extracting at the first and undoing extraction at the
second. Its norm has no factor k. This is the off-diagonal Bell Gram
identity, directly for local contractions.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function
open scoped ComplexConjugate

variable {T X Y : Register} {n : ℕ} {E R : Type} [Fintype E] [Fintype R]
  {c : Comb T X Y n} {s t : Fin n} {a : ℝ}

def fresh (C : Matrix (R × E) E ℂ) : Matrix (R × E) (Unit × E) ℂ :=
  Matrix.of fun p q => C p q.2

def port (C : Matrix (R × E) E ℂ) : Matrix (Unit × E) (R × E) ℂ :=
  Matrix.of fun p q => C (q.1,p.2) q.2

theorem fresh_bound {C : Matrix (R × E) E ℂ} (h : Bound a C) : Bound a (fresh C) := by
  intro v
  have he : fresh C *ᵥ v = C *ᵥ fun i => v ((),i) := by
    funext z
    simp [fresh, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [he, weight_prod v, Fintype.sum_unique]
  exact h _

theorem port_bound {C : Matrix (R × E) E ℂ} (h : Bound a C) :
    Bound (Fintype.card R * a) (port C) := by
  classical
  intro v
  let w (r : R) (e : E) := (C *ᵥ (fun i => v (r,i))) (r,e)
  have he : (fun e => (port C *ᵥ v) ((),e)) = ∑ r, w r := by
    funext e
    simp [port, w, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [weight_prod (port C *ᵥ v), Fintype.sum_unique]
  change weight (fun e => (port C *ᵥ v) ((),e)) ≤ _
  rw [he, weight_prod v, mul_assoc, Finset.mul_sum]
  refine (weight_sum_le _ _).trans ?_
  rw [Finset.card_univ]
  gcongr with r
  have hr := h (fun i => v (r,i))
  rw [weight_prod (C *ᵥ _)] at hr
  exact (Finset.single_le_sum (f := fun j => weight (fun e =>
    (C *ᵥ fun i => v (r,i)) (j,e))) (fun _ _ => weight_nonneg _) (Finset.mem_univ r)).trans hr

theorem port_cross (hst : s ≠ t) (C : Matrix (R × E) E ℂ)
    (v : Space c E Unit → ℂ) :
    touch c s (port C) (touch c t (port C)ᴴ v) =
      touch c t (fresh C)ᴴ (touch c s (fresh C) v) := by
  funext z
  rcases z with ⟨⟨⟩,h,y⟩
  simp only [touch_apply, port, fresh, Fintype.sum_prod_type, Fintype.sum_unique,
    Matrix.conjTranspose_apply, Matrix.of_apply, Function.update_of_ne hst,
    Function.update_of_ne (Ne.symm hst), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [Function.update_comm hst, mul_left_comm]

theorem port_overlap (hst : s ≠ t) (C : Matrix (R × E) E ℂ)
    (u v : Space c E Unit → ℂ) :
    overlap (touch c s (port C)ᴴ u) (touch c t (port C)ᴴ v) =
      overlap (touch c t (fresh C) u) (touch c s (fresh C) v) := by
  rw [← touch_adjoint, port_cross hst, touch_adjoint, Matrix.conjTranspose_conjTranspose]

theorem port_gram_entry {C : Matrix (R × E) E ℂ} (h : Bound a C) (ha : 0 ≤ a)
    (v : Fin n → Space c E Unit → ℂ) (s t : Fin n) :
    (overlap (touch c s (port C)ᴴ (v s)) (touch c t (port C)ᴴ (v t))).re ≤
      a * ((weight (v s) + weight (v t))/2) +
        if s = t then Fintype.card R * a * weight (v s) else 0 := by
  by_cases hs : s = t
  · subst t
    rw [ite_eq_left rfl, overlap_self, Complex.ofReal_re]
    exact (touch_bound ((port_bound h).adjoint (by positivity)) _ _).trans
      (le_add_of_nonneg_left (mul_nonneg ha (by
        have := weight_nonneg (v s)
        positivity)))
  · rw [ite_eq_right hs, add_zero, port_overlap hs]
    refine (overlap_re_le _ _).trans ?_
    linarith only [touch_bound (fresh_bound h) t (v s), touch_bound (fresh_bound h) s (v t)]

end QuantumSwitch.Accuracy.Lower.Frame
