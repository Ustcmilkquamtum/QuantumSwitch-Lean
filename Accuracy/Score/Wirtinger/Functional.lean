import Accuracy.Score.Wirtinger.Slice

/-!
# The physical score, in the original coordinates

J is the complex integrand in (scoreJ). Swapping the two trace
corrections proves the exact, signed conversion to the Gaussian score.
-/

open Matrix QIT QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] {K : CMatrix I} {x : Raw I} {p : ℝ}

def J (f : CMatrix I → CMatrix I) (K : CMatrix I) : ℂ :=
  (∑ i, ∑ j, (elementary i j * D f K (lift K (center (elementary i j)))).trace) /
    Fintype.card I

theorem J_entry (f : CMatrix I → CMatrix I) (K : CMatrix I) :
    J f K = (∑ i, ∑ j, D f K (lift K (center (elementary i j))) j i) / Fintype.card I := by
  simp only [J, elementary, Matrix.trace_single_mul, one_smul]

theorem J_coordinate {f : CMatrix I → CMatrix I} (hf : DifferentiableAt ℝ f K) :
    J f K = (∑ i, ∑ j, ∑ a, ∑ b, ((Kᴴ)⁻¹ * center (elementary i j)) a b *
      wir (a,b) (fun x => f (array x) j i) (flat K)) / Fintype.card I := by
  simp only [J_entry, coordinate_sum hf, lift_apply]

theorem diagonal_sum (I : Type) [Fintype I] [DecidableEq I] :
    (∑ i : I, elementary i i) = 1 := by
  ext i j
  simp [Matrix.sum_apply, elementary, Matrix.single_apply, ite_and, Matrix.one_apply, eq_comm]

theorem trace_elementary (i j : I) :
    (elementary i j).trace = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [elementary, Matrix.trace_single_eq_same]
  simp [elementary, h, Matrix.trace_single_eq_of_ne _ _ _ h]

theorem center_exchange (A : CMatrix I →ₗ[ℂ] CMatrix I) :
    ∑ i, ∑ j, A (center (elementary i j)) j i =
      ∑ i, ∑ j, center (A (elementary i j)) j i := by
  simp only [center, scalar, map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_sub_distrib, trace_elementary, Matrix.one_apply]
  congr 1
  simp only [ite_div, zero_div, ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Matrix.trace_sum, ← map_sum, diagonal_sum]
  change (1 / (Fintype.card I : ℂ)) * (A 1).trace = _
  ring

theorem J_center (f : CMatrix I → CMatrix I) (K : CMatrix I) :
    J f K = (∑ i, ∑ j, center (D f K (lift K (elementary i j))) j i) /
      Fintype.card I := by
  rw [J_entry]
  congr 1
  exact center_exchange ((D f K).comp (lift K))

theorem divergence_relation [Nonempty I] {F : CMatrix I → CMatrix I}
    (hF : DifferentiableAt ℝ F (gram K)) (hs : Smooth (F ∘ success p))
    (hK : gram K = success p x) (hk : IsUnit K) :
    divergence (fun y => center (F (success p y))) x =
      (σ I:ℂ) * ((-p:ℂ)/2) * (Fintype.card I : ℂ) * J (F ∘ gram) K := by
  have h := (response_jet hF hs hK hk).center
  rw [divergence, Fintype.sum_prod_type, J_center, mul_assoc _ (Fintype.card I : ℂ),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  simp only [Function.comp_apply] at h
  simp only [h.diff, center_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem score_relation [Nonempty I] {F : CMatrix I → CMatrix I}
    (hF : DifferentiableAt ℝ F (gram K)) (hs : Smooth (F ∘ success p))
    (hK : gram K = success p x) (hk : IsUnit K) :
    score (fun y => center (F (success p y))) x =
      -(p/2) * (J (F ∘ gram) K).re := by
  have e : (σ I:ℂ) * ((-p:ℂ)/2) * (Fintype.card I : ℂ) =
      ((σ I * (-p/2) * Fintype.card I : ℝ):ℂ) := by push_cast; rfl
  rw [score, divergence_relation hF hs hK hk, e, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have := σ_pos I
  field_simp

end QuantumSwitch.Accuracy.Score.Wirtinger
