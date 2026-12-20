import Accuracy.Lower.Frame.Returned

/-!
# The ordered response on both endpoint registers

The output part acts after the circuit. Retaining all the matrix
directions as a direct sum permits contraction against its row norm.
The bound holds for both positions of the output endpoint.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

variable {k n : ℕ} {C : Protocol k n}

abbrev Residual (C : Protocol k n) := Fin k × (Fin n → Private k) × C.env × Bit × Fin 3 × Bit

def view (v : State C) (p : Residual C) (i : Fin k) :=
  v (p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2,i)

theorem view_weight (v : State C) :
    weight v = ∑ p, weight (view v p) := by
  simp only [weight, Fintype.sum_prod_type, view]

theorem row_visible {P : CMatrix (Pair k)} (hp : Bound 1 P) (w : Pair k → State C) :
    weight (∑ l, endOut C (part P l) (w l)) ≤ (k : ℝ) * ∑ l, weight (w l) := by
  have he (p : Residual C) :
      view (∑ l, endOut C (part P l) (w l)) p =
        rowOp P *ᵥ fun q => view (w q.2) p q.1 := by
    funext i
    simp only [view, Finset.sum_apply]
    conv => rhs; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    exact endOut_apply (part P l) (w l) _ _ _ _ _ _ _
  simp_rw [view_weight (w _)]
  rw [view_weight, Finset.sum_comm (s := Finset.univ (α := Pair k)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [he]
  have hr := row_bound hp (fun q => view (w q.2) p q.1)
  rwa [weight_prod_right (fun q : Fin k × Pair k => view (w q.2) p q.1)] at hr

namespace Location

variable {B A : Location k n} {c d : Bit} {I : Finset (Pair k)}

def correlation (C : Protocol k n) (B A : Location k n) (c d : Bit)
    (I : Finset (Pair k)) (rev : Bool) (P D : CMatrix (Pair k)) : State C →ₗ[ℂ] State C :=
  (k : ℂ)⁻¹ • ∑ l, (endOut C (part D l)).comp (L C B A c d I rev P l)

theorem correlation_apply (B A : Location k n) (c d : Bit)
    (I : Finset (Pair k)) (rev : Bool) (P D : CMatrix (Pair k)) (v : State C) :
    correlation C B A c d I rev P D v =
      (k : ℂ)⁻¹ • ∑ l, endOut C (part D l) (L C B A c d I rev P l v) := by
  simp only [correlation, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]

theorem L_endOut (B A : Location k n) (c d : Bit) (I : Finset (Pair k))
    (rev : Bool) (P : CMatrix (Pair k)) (l : Pair k) (M : CMatrix (Fin k)) (v : State C) :
    L C B A c d I rev P l (endOut C M v) = endOut C M (L C B A c d I rev P l v) :=
  L_out (C := C) B A c d I rev P l (returned M) v

theorem correlation_adjoint (B A : Location k n) (c d : Bit) (hI : SymmetricMask I)
    (rev : Bool) (P D : CMatrix (Pair k)) (u v : State C) :
    overlap u (correlation C B A c d I rev P D v) =
      overlap (correlation C B A d c I rev (turn P) (turn D) u) v := by
  rw [correlation_apply, correlation_apply, overlap_smul_right, overlap_smul_left,
    overlap_sum_right, overlap_sum_left, show conj (k : ℂ)⁻¹ = (k : ℂ)⁻¹ by simp]
  apply congrArg ((k : ℂ)⁻¹ * ·)
  conv => rhs; rw [sum_swap_all]
  apply Finset.sum_congr rfl
  intro l _
  rw [endOut_adjoint, L_adjoint B A c d hI, part_adjoint, L_endOut]

theorem correlation_bound [NeZero k] {b : Base (Wire k) (Private k) n} {v : State C}
    {P D : CMatrix (Pair k)} (hkn : k ≤ n) (hB : B.Fits b) (hA : A.Fits b)
    (hBA : Disjoint B.slots A.slots) (hcd : c ≠ d) (I : Finset (Pair k))
    (rev : Bool) (hp : Bound 1 P) (hd : Bound 1 D)
    (hv : v ∈ sector C (Fin k) (b.before 0)) {M : CMatrix (Visible k)} (hM : Bound 1 M) :
    weight (correlation C B A c d I rev P D (outMap C (Private k) (Fin k) M v)) ≤
      1024 * (n : ℝ)^2 * ((k : ℝ)⁻¹)^2 * weight v := by
  rw [correlation_apply, weight_scale, norm_inv, Complex.norm_natCast]
  have h := L_units hkn hB hA hBA hcd I rev hp hv
  have he := Finset.sum_le_sum (s := Finset.univ) fun l _ =>
    outMap_bound hM (L C B A c d I rev P l v)
  simp only [one_mul] at he
  simp only [L_out]
  refine (mul_le_mul_of_nonneg_left ((row_visible hd _).trans (mul_le_mul_of_nonneg_left
    (he.trans h) (by positivity))) (by positivity)).trans (le_of_eq ?_)
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

end Location
end QuantumSwitch.Accuracy.Lower.Frame
