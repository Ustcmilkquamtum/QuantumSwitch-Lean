import Paper.Lower.Reverse.Projection

/-!
# Acting on a chosen tensor factor without discarding its complement
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

open QIT Matrix
open scoped Matrix.Norms.L2Operator

/-- An explicitly chosen coordinate of the basis. Put changes this coordinate
while retaining all others. The three equations give a product decomposition. -/
structure Block (X I : Type) where
  get : X → I
  put : X → I → X
  get_put : ∀ x i, get (put x i) = i
  put_get : ∀ x, put x (get x) = x
  put_put : ∀ x i j, put (put x i) j = put x j

namespace Block

variable {X I : Type} (B : Block X I)

def splitAt (i : I) : X ≃ {x : X // B.get x = i} × I where
  toFun x := (⟨B.put x i,B.get_put x i⟩,B.get x)
  invFun z := B.put z.1 z.2
  left_inv x := by simp [B.put_put, B.put_get]
  right_inv z := by
    rcases z with ⟨⟨x,hx⟩,j⟩
    simp [B.get_put, B.put_put, ← hx, B.put_get]

variable [Fintype I]

def act (M : CMatrix I) : Module.End ℂ (X → ℂ) where
  toFun v x := ∑ i, M (B.get x) i * v (B.put x i)
  map_add' v w := by
    funext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    funext x
    simp [Finset.mul_sum, mul_left_comm]

theorem act_apply (M : CMatrix I) (v : X → ℂ) (x : X) :
    B.act M v x = ∑ i, M (B.get x) i * v (B.put x i) := rfl

theorem act_on (M : CMatrix I) (v : X → ℂ) (x : X) (i : I) :
    B.act M v (B.put x i) = (M *ᵥ (v ∘ B.put x)) i := by
  simp [act_apply, B.get_put, B.put_put, Matrix.mulVec, dotProduct]

theorem act_mul (M N : CMatrix I) (v : X → ℂ) :
    B.act (M * N) v = B.act M (B.act N v) := by
  funext x
  simp only [act_apply, Matrix.mul_apply, B.get_put, B.put_put, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem act_sub (M N : CMatrix I) (v : X → ℂ) :
    B.act (M - N) v = B.act M v - B.act N v := by
  funext x
  simp [act_apply, sub_mul, Finset.sum_sub_distrib]

theorem act_one [DecidableEq I] (v : X → ℂ) : B.act 1 v = v := by
  funext x
  simp [act_apply, Matrix.one_apply, B.put_get]

theorem act_sum {J : Type} (s : Finset J) (M : J → CMatrix I) (v : X → ℂ) :
    B.act (∑ j ∈ s, M j) v = ∑ j ∈ s, B.act (M j) v := by
  funext x
  simp only [act_apply, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

variable [Fintype X] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
theorem spread (i : I) {Y : Type} [AddCommMonoid Y] (f : X → Y) :
    ∑ x, f x = ∑ z : {x : X // B.get x = i}, ∑ j, f (B.put z j) := by
  rw [← Equiv.sum_comp (B.splitAt i).symm f, Fintype.sum_prod_type]
  rfl

theorem act_adjoint (M : CMatrix I) (u v : X → ℂ) :
    overlap u (B.act M v) = overlap (B.act Mᴴ u) v := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [overlap, overlap, B.spread i, B.spread i]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [act_on]
  exact adjoint_pair M (u ∘ B.put z) (v ∘ B.put z)

theorem projector {M : CMatrix I} (ha : Mᴴ = M) (hi : M * M = M) :
    Projector (B.act M) := by
  constructor
  · intro u v
    rw [act_adjoint, ha]
  · intro v
    rw [← act_mul, hi]

theorem act_bound (M : CMatrix I) (v : X → ℂ) :
    weight (B.act M v) ≤ ‖M‖ ^ 2 * weight v := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [weight, weight, B.spread i, B.spread i, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [act_on]
  exact Bound.of_norm M (v ∘ B.put z)

theorem overlap_bound (M : CMatrix I) (v : X → ℂ) :
    (overlap v (B.act M v)).re ≤ ‖M‖ * weight v := by
  apply le_trans (Complex.re_le_norm _)
  have h := (overlap_sq v (B.act M v)).trans (mul_le_mul_of_nonneg_left (B.act_bound M v)
    (weight_nonneg v))
  have he : weight v * (‖M‖ ^ 2 * weight v) = (‖M‖ * weight v) ^ 2 := by ring
  rw [he] at h
  exact le_of_sq_le_sq h (mul_nonneg (norm_nonneg _) (weight_nonneg _))

end Block

end

end QuantumSwitch.Paper.Lower.Reverse
