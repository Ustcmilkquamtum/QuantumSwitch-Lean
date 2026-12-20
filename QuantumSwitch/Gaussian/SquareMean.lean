import QuantumSwitch.Gaussian.Polar

/-! # Second moments and elementary Hilbert–Schmidt estimates -/

open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

theorem pull_integral {X Y F : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {ν : Measure Y}
    {f : X → Y} (hf : MeasurePreserving f μ ν) {g : Y → F} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

variable {I J : Type} [Fintype I] [Fintype J]

theorem eval_preserving (i : I) : MeasurePreserving (fun x : I → ℂ => x i)
    (standard I) standardOne :=
  measurePreserving_eval (fun _ : I => standardOne) i

theorem entry_integrable (i : I) (n : ℕ) :
    Integrable (fun x : I → ℂ => ‖x i‖^(2*n)) (standard I) :=
  (eval_preserving i).integrable_comp_of_integrable (norm_moment_integrable n)

theorem lengthSq_integrable (I : Type) [Fintype I] :
    Integrable (lengthSq (I := I)) (standard I) :=
  integrable_finsetSum _ fun i _ => entry_integrable i 1

theorem mean_lengthSq (I : Type) [Fintype I] :
    (∫ x, lengthSq x ∂standard I) = (Fintype.card I : ℝ) := by
  have h (i : I) : (∫ x, ‖x i‖^2 ∂standard I) = 1 := by
    exact (pull_integral (eval_preserving i) (norm_moment_integrable 1).aestronglyMeasurable).trans
      ((norm_moment 1).trans (by simp))
  rw [show lengthSq (I := I) = fun x => ∑ i, ‖x i‖^2 from rfl,
    integral_finsetSum _ (fun i _ => entry_integrable i 1)]
  simp [h]

theorem lengthSq_rows (A : Matrix I J ℂ) :
    lengthSq (entries A) = ∑ i, lengthSq (A i) := lengthSq_sum _

theorem lengthSq_mv_hs (A : Matrix I J ℂ) (v : J → ℂ) :
    lengthSq (A *ᵥ v) ≤ lengthSq (entries A) * lengthSq v := by
  rw [lengthSq_rows,Finset.sum_mul]
  exact sum_le_sum fun i _ => lengthSq_dot (A i) v

theorem op_sq_le [DecidableEq J] (A : Matrix I J ℂ) : ‖A‖^2 ≤ lengthSq (entries A) := by
  refine matrix_le A (lengthSq_nonneg _) fun v hv => ?_
  exact (lengthSq_mv_hs A v).trans_eq (by rw [hv,mul_one])

theorem op_sq_upper [DecidableEq J] (A : Matrix I J ℂ) :
    lengthSq (entries A) ≤ Fintype.card J * ‖A‖^2 := by
  have he : lengthSq (entries A) = ∑ j, lengthSq (A *ᵥ Pi.single j 1) := by
    rw [lengthSq_rows]
    unfold lengthSq
    rw [sum_comm]
    simp [Matrix.mulVec_single]
  rw [he,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun j _ => (lengthSq_mv A _).trans_eq ?_
  simp [lengthSq,Pi.single_apply, apply_ite norm, ite_pow]

variable [DecidableEq J]

theorem radius_length (x : I × J → ℂ) : lengthSq (entries (radiusMat x)) = lengthSq x := by
  apply Complex.ofReal_injective
  rw [lengthSq_entries,radiusMat_star,radiusMat_sq,← lengthSq_entries,entries_array]

theorem radius_integrable (I J : Type) [Fintype I] [Fintype J] [DecidableEq J] :
    Integrable (radiusMat (E := I) (K := J)) (standard (I × J)) := by
  refine ((lengthSq_integrable _).add (integrable_const (1 : ℝ))).mono'
    radiusMat_continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have h := op_sq_le (radiusMat x)
  rw [radius_length] at h
  change ‖radiusMat x‖ ≤ lengthSq x + 1
  nlinarith [sq_nonneg (‖radiusMat x‖ - 1)]

end QuantumSwitch.Gaussian
