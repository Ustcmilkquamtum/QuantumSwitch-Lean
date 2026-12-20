import Accuracy.Lower.Frame.LocalBound

/-!
# Local readouts

After an isometric query, read a linear map on the external spectator
and the emitted record. Composition, a squared-norm bound, and a sum
of two different tests preserve this description.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped Kronecker

variable {T X Y : Register} {n : ℕ} {E R S U : Type}
  [Fintype E] [Fintype R] [Fintype S] [Fintype U]
  {c : Comb T X Y n} {s : Fin n} {b : Base T E n}

/-- The output order is (test coordinate, visible target). -/
def seen {T : Type} (A : E → CMatrix T) (M : Matrix S (R × E) ℂ) : Matrix (S × T) (R × T) ℂ :=
  Matrix.of fun p q => ∑ i, M p.1 (q.1,i) * A i p.2 q.2

omit [Fintype R] [Fintype S] in
theorem seen_eq (A : E → CMatrix T) (M : Matrix (S × E) (R × E) ℂ) :
    localOp (afterRule M A) = seen A M := by
  ext ⟨⟨a,e⟩,y⟩ ⟨r,x⟩
  exact after_entry M A a e y r x

omit [Fintype R] [Fintype U] in
theorem seen_comp {T : Type} [Fintype T] [DecidableEq T] (A : E → CMatrix T) (M : Matrix S (R × E) ℂ) (N : Matrix U S ℂ) :
    seen A (N * M) = (N ⊗ₖ (1 : CMatrix T)) * seen A M := by
  ext ⟨u,y⟩ ⟨r,x⟩
  simp [seen, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem seen_bound {T : Type} [Fintype T] [DecidableEq T] (A : E → CMatrix T) (M : Matrix S (R × E) ℂ) {N : Matrix U S ℂ}
    {a : ℝ} (h : Bound a N) (v : R × T → ℂ) :
    weight (seen A (N * M) *ᵥ v) ≤ a * weight (seen A M *ᵥ v) := by
  rw [seen_comp, ← Matrix.mulVec_mulVec]
  exact h.tensor_right _

def stack (M : Matrix (S × E) (R × E) ℂ) (N : Matrix (U × E) (R × E) ℂ) :
    Matrix ((S ⊕ U) × E) (R × E) ℂ :=
  Matrix.of fun p q => Sum.elim (fun s => M (s,p.2) q) (fun u => N (u,p.2) q) p.1

theorem stack_weight (M : Matrix (S × E) (R × E) ℂ) (N : Matrix (U × E) (R × E) ℂ)
    (s : Fin n) (v : Space c E R → ℂ) :
    weight (touch c s (stack M N) v) =
      weight (touch c s M v) + weight (touch c s N v) := by
  simp only [weight, Fintype.sum_prod_type, Fintype.sum_sum_type, touch_apply,
    stack, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]

theorem stack_seen {T : Type} [Fintype T] (A : E → CMatrix T) (M : Matrix (S × E) (R × E) ℂ)
    (N : Matrix (U × E) (R × E) ℂ) (v : R × T → ℂ) :
    weight (seen A (stack M N) *ᵥ v) =
      weight (seen A M *ᵥ v) + weight (seen A N *ᵥ v) := by
  simp only [weight, Fintype.sum_prod_type, Fintype.sum_sum_type, seen, stack, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct]

theorem fresh_le [Nonempty E] [DecidableEq R] [DecidableEq S] [DecidableEq U]
    (M : Matrix (S × E) (R × E) ℂ) (N : Matrix (U × E) (R × E) ℂ)
    {v : Space c E R → ℂ} (hv : v ∈ sector c R (b.before s.val)) {a : ℝ}
    (h : ∀ w, weight (seen (b.family s) M *ᵥ w) ≤
       a * weight (seen (b.family s) N *ᵥ w)) :
    weight (touch c s M v) ≤ a * weight (touch c s N v) :=
  fresh_bound_at M N hv (by simp only [seen_eq]; exact h)

end QuantumSwitch.Accuracy.Lower.Frame
