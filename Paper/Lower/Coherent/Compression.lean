import Paper.Lower.Coherent.Order

/-!
# Norm and overlap comparisons for a reducing projection
-/

namespace QuantumSwitch.Paper.Lower.Coherent

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Young
open QuantumSwitch.Young.Bell
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    {J : Matrix Y X ℂ} {Q : CMatrix X}

theorem value_le (M : CMatrix X) (u v : X → ℂ) {b : ℝ} (hb : ‖M‖ ≤ b) :
    ‖overlap u (M *ᵥ v)‖ ≤ b * ((weight u + weight v) / 2) := by
  have hu := weight_nonneg u
  have hv := weight_nonneg v
  have hx := (norm_nonneg M).trans hb
  have ha := (Bound.of_norm M).mono (pow_le_pow_left₀ (norm_nonneg _) hb 2) v
  apply le_of_sq_le_sq _ (by positivity)
  refine (overlap_sq _ _).trans ((mul_le_mul_of_nonneg_left ha hu).trans ?_)
  nlinarith only [mul_nonneg (sq_nonneg b) (sq_nonneg (weight u - weight v))]

omit [DecidableEq X] in
theorem projection_split (hq : Qᴴ = Q) (hs : Q * Q = Q) (v : X → ℂ) :
    weight (Q *ᵥ v) + weight (v - Q *ᵥ v) = weight v := by
  have hz : overlap (Q *ᵥ v) (v - Q *ᵥ v) = 0 := by
    rw [← hq,← adjoint_pair, hq, mulVec_sub, mulVec_mulVec,hs, sub_self,overlap_zero_right]
  rw [← weight_add_orthogonal hz, add_comm, sub_add_cancel]

omit [DecidableEq X] in
theorem input_le (hq : Qᴴ = Q) (hs : Q * Q = Q)
    (hl : (1/4 : ℝ) • Q ≤ Jᴴ * J) (v : X → ℂ) :
    weight v ≤ 4 * weight (J *ᵥ v) + weight (v - Q *ᵥ v) := by
  have ha : overlap v (Q *ᵥ v) = (weight (Q *ᵥ v) : ℂ) := by
    have h := gram_energy Q v
    rwa [hq,hs] at h
  have h : 0 ≤ (overlap v ((Jᴴ * J - (1/4 : ℝ) • Q) *ᵥ v)).re :=
    (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hl).dotProduct_mulVec_nonneg v)).1
  rw [sub_mulVec,smul_mulVec,overlap_sub_right,gram_energy] at h
  change 0 ≤ ((weight (J *ᵥ v) : ℂ) - overlap v (((1/4 : ℝ) : ℂ) • (Q *ᵥ v))).re at h
  rw [overlap_smul_right,ha,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.ofReal_re] at h
  linarith only [h,projection_split hq hs v]

theorem compressed_difference (hq : Qᴴ = Q) (hs : Q * Q = Q)
    (hc : Commute (Jᴴ * J) Q) (u v : X → ℂ) :
    overlap (J *ᵥ u) (J *ᵥ v) - overlap u v =
      overlap u (((Jᴴ * J - 1) * Q) *ᵥ v) +
      overlap (u - Q *ᵥ u) ((Jᴴ * J - 1) *ᵥ (v - Q *ᵥ v)) := by
  let A := Jᴴ * J - 1
  have he : Commute A Q := hc.sub_left (Commute.one_left _)
  have hz : overlap (Q *ᵥ u) (A *ᵥ (v - Q *ᵥ v)) = 0 := by
    rw [← hq, ← adjoint_pair, hq, mulVec_mulVec,← he.eq,← mulVec_mulVec,
      mulVec_sub,mulVec_mulVec,hs,sub_self,mulVec_zero,overlap_zero_right]
  rw [overlap_sub_left,hz,sub_zero,← overlap_add_right,← mulVec_mulVec,
    ← Matrix.mulVec_add, add_sub_cancel, Matrix.sub_mulVec, Matrix.one_mulVec,
    overlap_sub_right, ← Matrix.mulVec_mulVec, adjoint_pair Jᴴ,conjTranspose_conjTranspose]

theorem overlap_estimate [Nonempty X] (hq : Qᴴ = Q) (hs : Q * Q = Q)
    (hc : Commute (Jᴴ * J) Q) {a b : ℝ}
    (ha : ‖(Jᴴ * J - 1) * Q‖ ≤ a) (hb : ‖Jᴴ * J‖ ≤ b) (u v : X → ℂ) :
    ‖overlap (J *ᵥ u) (J *ᵥ v) - overlap u v‖ ≤
      a * ((weight u + weight v) / 2) +
      (b+1) * ((weight (u - Q *ᵥ u) + weight (v - Q *ᵥ v)) / 2) := by
  have h : ‖Jᴴ * J - 1‖ ≤ b+1 :=
    (norm_sub_le _ _).trans (add_le_add hb (le_of_eq norm_one))
  rw [compressed_difference hq hs hc]
  exact (norm_add_le _ _).trans (add_le_add (value_le _ _ _ ha) (value_le _ _ _ h))

end

end QuantumSwitch.Paper.Lower.Coherent
