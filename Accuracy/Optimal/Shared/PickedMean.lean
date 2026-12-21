import Accuracy.Optimal.Shared.Picked

/-!
# An exact tilted direction average

Bias the common finite quadrature by the 2n-th power of the overlap
with u. Its first matrix moment has a scalar part and a rank-one part,
which will give a lower bound for an exponential directional average.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young

variable {T : Type} [Fintype T] [DecidableEq T]

omit [DecidableEq T] in
theorem form_order {A B : CMatrix T} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (he : ∀ v, star v ⬝ᵥ A *ᵥ v ≤ star v ⬝ᵥ B *ᵥ v) : A ≤ B := by
  rw [Matrix.le_iff]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hb.sub ha)
  intro v
  rw [sub_mulVec,dotProduct_sub,sub_nonneg]
  exact he v

omit [DecidableEq T] in
theorem form_ext {A B : CMatrix T} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (he : ∀ v, star v ⬝ᵥ A *ᵥ v = star v ⬝ᵥ B *ᵥ v) : A = B :=
  le_antisymm (form_order ha hb fun v => (he v).le) (form_order hb ha fun v => (he v).ge)

omit [DecidableEq T] in
theorem ray_trace_lengthSq (v : T → ℂ) : (ray v).trace = (lengthSq v : ℂ) := by
  rw [ray,trace_vecMulVec,dotProduct_comm,← lengthSq_inner]

namespace RowRule

variable {n : ℕ} (F : RowRule T (n+1))

def pickedWeight (u : T → ℂ) (j : Fin F.size) : ℝ :=
  ((n+1 : ℕ) : ℝ) * (symDimension (Fintype.card T) (n+1) *
    (F.weight j * (‖star (F.sample j) ⬝ᵥ u‖^2)^n))

theorem pickedWeight_nonneg [Nonempty T] (u : T → ℂ) (j : Fin F.size) :
    0 ≤ F.pickedWeight u j :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (symDimension_pos Fintype.card_pos _).le
    (mul_nonneg (F.weight_nonneg _) (by positivity)))

theorem picked_form {u : T → ℂ} (hu : lengthSq u = 1) (v : T → ℂ) :
    star v ⬝ᵥ ((∑ j, F.pickedWeight u j • ray (F.sample j)) *ᵥ v) =
      star v ⬝ᵥ ((1 + (n : ℝ) • ray u) *ᵥ v) := by
  have h := picked_sym_form n hu v
  rw [← F.complete le_rfl (Finset.univ : Finset (Fin (n+1))),
    Finset.card_univ,Fintype.card_fin] at h
  simp only [smul_mulVec,sum_mulVec,dotProduct_smul,dotProduct_sum,
    picked_ray_form,Finset.smul_sum] at h
  rw [add_mulVec,one_mulVec,dotProduct_add,← lengthSq_inner,smul_mulVec,
    dotProduct_smul,ray_form,Complex.real_smul,Complex.ofReal_natCast,← h]
  rw [sum_mulVec,dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pickedWeight,smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_natCast,smul_eq_mul,mul_assoc]

theorem picked_matrix [Nonempty T] {u : T → ℂ} (hu : lengthSq u = 1) :
    ∑ j, F.pickedWeight u j • ray (F.sample j) = 1 + (n : ℝ) • ray u := by
  apply form_ext _ _ (F.picked_form hu)
  · exact (Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun j _ =>
      smul_nonneg (F.pickedWeight_nonneg u j) (ray_nonneg (F.sample j)))).isHermitian
  · exact (Matrix.nonneg_iff_posSemidef.mp (add_nonneg zero_le_one
      (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) (ray_nonneg u)))).isHermitian

theorem picked_total [Nonempty T] {u : T → ℂ} (hu : lengthSq u = 1) :
    ∑ j, F.pickedWeight u j = (Fintype.card T : ℝ) + n := by
  have h := congrArg Matrix.trace (F.picked_matrix hu)
  simp only [trace_sum,trace_smul,ray_trace_lengthSq,F.unit,hu,trace_add,trace_one,Complex.real_smul,
    Complex.ofReal_one,mul_one] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_natCast] using h

end RowRule
end QuantumSwitch.Accuracy.Optimal.Shared
