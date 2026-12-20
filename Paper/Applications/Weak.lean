import Paper.Lower.Flags.Norm
import QuantumSwitch.Stinespring.Applications.Counting.Moments

/-!
# S4.C. A remainder bound for the weak-coupling estimate

If the no-count effect differs from the identity in operator norm by
at most one half, the survival activity differs from the single-click
estimate by at most twice the squared norm of that difference.
-/

namespace QuantumSwitch.Counting

open QIT Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {T E : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]

theorem state_expectation (ρ : State T) (M : CMatrix T) :
    ‖(ρ.matrix * M).trace‖ ≤ ‖M‖ := by
  obtain ⟨L,hL,he⟩ := Paper.Lower.Flags.scale_down M
  have hu : ‖(ρ.matrix * L).trace‖ ≤ 1 :=
    (traceNorm_variational_contraction_abs_trace_le _ _ hL).trans_eq (DME.traceNorm_state ρ)
  conv_lhs => rw [he,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) hu

theorem activity_remainder (ρ : State T) {G : CMatrix T} (h : IsUnit G.det) :
    ((ρ.matrix * G⁻¹).trace - 1) - (1 - (ρ.matrix * G).trace) =
      (ρ.matrix * ((1-G) * G⁻¹ * (1-G))).trace := by
  have he : (1-G) * G⁻¹ * (1-G) = (G⁻¹ - 1) - (1-G) := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_nonsing_inv _ h,Matrix.mul_sub,
      Matrix.mul_one,Matrix.sub_mul,Matrix.nonsing_inv_mul _ h,Matrix.one_mul]
  rw [he,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,
    Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,ρ.trace_eq_one]

theorem inverse_small [Nonempty T] {G : CMatrix T} (h : IsUnit G.det)
    (hδ : ‖1-G‖ ≤ 1/2) : ‖G⁻¹‖ ≤ 2 := by
  have he : 1 + (1-G) * G⁻¹ = G⁻¹ := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_nonsing_inv _ h]
    abel
  have hh := (norm_add_le (1 : CMatrix T) ((1-G)*G⁻¹)).trans
    (add_le_add le_rfl ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))))
  rw [he,norm_one] at hh
  linarith only [hh]

theorem weak_coupling [Nonempty T] (ρ : State T) (U : Matrix.unitaryGroup (T × E) ℂ)
    (z : E) (h : (effect U.val z).PosDef) (hδ : ‖1 - effect U.val z‖ ≤ 1/2) :
    ‖((ρ.matrix * (effect U.val z)⁻¹).trace - 1) -
      (1 - (select U.val z ρ.matrix).trace)‖ ≤ 2*‖1 - effect U.val z‖^2 := by
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
  rw [select_trace,activity_remainder ρ hi]
  refine (state_expectation _ _).trans ((norm_mul_le _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (inverse_small hi hδ) (norm_nonneg _)))
    (norm_nonneg _)).trans_eq ?_
  ring

end

end QuantumSwitch.Counting
