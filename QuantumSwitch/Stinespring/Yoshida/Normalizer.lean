import QuantumSwitch.Stinespring.Yoshida.Frame

/-!
# Strict positivity of the normalizer

Let D be the vertical stack of F(Eᵢⱼ) and J the stack of Eᵢⱼ. Unitarity gives
J†D = |G| I, while the bimodule relation gives D†D = |G| F(I). Thus D has
full column rank and F(I) has a positive inverse. This argument does not
need the representation to be faithful and applies to every tensor degree.
-/

namespace QuantumSwitch.Yoshida

open QIT Matrix
open scoped ComplexOrder

noncomputable section

variable {G H : Type} [Group G] [Fintype G] [Fintype H] [DecidableEq H]

variable (U : Rep G H)

def stack (L : MatrixMap H H) : Matrix ((H × H) × H) H ℂ :=
  Matrix.of fun p k => L (Matrix.single p.1.1 p.1.2 1) p.2 k

theorem stack_mul (L K : MatrixMap H H) :
    (stack L)ᴴ * stack K =
      ∑ i, ∑ j, (L (Matrix.single i j 1))ᴴ * K (Matrix.single i j 1) := by
  ext x y
  simp only [stack, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.of_apply]

theorem frame_unit (i j : H) :
    frame U (Matrix.single i j 1) = ∑ g, star (op U g i j) • op U g := by
  rw [frame_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul, Matrix.conjTranspose_apply]

theorem stack_frame (L : MatrixMap H H) :
    (stack L)ᴴ * stack (frame U) = ∑ g, (L (op U g))ᴴ * op U g := by
  rw [stack_mul]
  simp_rw [frame_unit, Matrix.mul_sum, Matrix.mul_smul]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [MatrixMap.map_eq_sum_single L (op U g)]
  simp only [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.conjTranspose_smul,
    Matrix.smul_mul]

theorem stack_left_inverse :
    (stack (LinearMap.id : MatrixMap H H))ᴴ * stack (frame U) =
      (Fintype.card G : ℂ) • (1 : CMatrix H) := by
  rw [stack_frame]
  simp only [LinearMap.id_apply, op_adjoint_mul, Finset.sum_const, Finset.card_univ,
    Nat.cast_smul_eq_nsmul]

theorem stack_gram :
    (stack (frame U))ᴴ * stack (frame U) = (Fintype.card G : ℂ) • center U := by
  have h := congrArg Matrix.conjTranspose (stack_frame U (frame U))
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_sum, frame_op, ← Matrix.mul_assoc, op_adjoint_mul,
    Matrix.one_mul] at h
  simpa only [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul] using h

theorem stack_injective : Function.Injective (stack (frame U)).mulVec := by
  intro x y h
  have h' := congrArg (fun z => (stack (LinearMap.id : MatrixMap H H))ᴴ.mulVec z) h
  simp only [Matrix.mulVec_mulVec, stack_left_inverse, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h'
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact smul_right_injective _ hc h'

theorem center_pos : (center U).PosDef := by
  have h := Matrix.PosDef.conjTranspose_mul_self _ (stack_injective U)
  rw [stack_gram] at h
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hi : (0 : ℂ) < (Fintype.card G : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact_mod_cast (show (0 : ℝ) < (Fintype.card G : ℝ)⁻¹ from by positivity)
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.smul hi

/-- The inverse weights all the irreducible sectors simultaneously. -/
def weight : CMatrix H := (center U)⁻¹

theorem weight_pos : (weight U).PosDef := (center_pos U).inv

theorem center_weight : center U * weight U = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (center_pos U).isUnit)

theorem weight_center : weight U * center U = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (center_pos U).isUnit)

theorem weight_comm (g : G) : weight U * op U g = op U g * weight U := by
  calc
    _ = weight U * op U g * (center U * weight U) := by rw [center_weight, Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (weight U) (op U g), ← center_comm,
        ← Matrix.mul_assoc, weight_center, Matrix.one_mul]

theorem frame_weight : frame U (weight U) = 1 := by
  have h := frame_center_left U (weight U)
  rw [center_weight] at h
  calc
    _ = weight U * (center U * frame U (weight U)) := by
      rw [← Matrix.mul_assoc, weight_center, Matrix.one_mul]
    _ = 1 := by rw [← h]; exact weight_center U

/-- The trace of the decoded block is exactly the input trace. -/
theorem normalized_trace (X : CMatrix H) : (frame U X * weight U).trace = X.trace := by
  rw [trace_frame, frame_weight, Matrix.mul_one]

end

end QuantumSwitch.Yoshida
