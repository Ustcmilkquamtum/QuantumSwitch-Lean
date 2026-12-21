import Accuracy.Optimal.Shared.DirectionAverage

/-!
# Directional moments control an operator tail

The moment hypothesis is only for fixed directions. No eigenvector
selection depending measurably on a history is needed. A finite average
dominates the threshold pointwise on the exceptional set.
-/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

variable {T : Type} [Fintype T] [DecidableEq T] {B : CMatrix T}

omit [DecidableEq T] in
theorem realForm_coe (hb : B.IsHermitian) (u : T → ℂ) :
    (realForm B u : ℂ) = star u ⬝ᵥ B *ᵥ u := by
  have he : star (star u ⬝ᵥ B *ᵥ u) = star u ⬝ᵥ B *ᵥ u := by
    rw [← star_dotProduct,← Young.hermitian_pair hb.eq]
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im he
    rw [← starRingEnd_apply,Complex.conj_im] at him
    rw [Complex.ofReal_im]
    linarith

omit [DecidableEq T] in
theorem realForm_vector_smul (B : CMatrix T) (a : ℂ) (u : T → ℂ) :
    realForm B (a • u) = ‖a‖^2 * realForm B u := by
  rw [realForm,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,mul_comm (star a),← starRingEnd_apply,
    Complex.mul_conj,Complex.re_ofReal_mul,Complex.sq_norm,realForm]

theorem form_le_of_unit (hb : B.IsHermitian) {t : ℝ}
    (h : ∀ u : T → ℂ, lengthSq u = 1 → realForm B u ≤ t) : B ≤ t • (1 : CMatrix T) := by
  have hi : (t • (1 : CMatrix T)).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_one]
  apply form_order hb hi
  intro v
  rw [← realForm_coe hb,← realForm_coe hi,realForm_smul,realForm_one]
  suffices realForm B v ≤ t * lengthSq v by exact_mod_cast this
  by_cases hv : v = 0
  · simp [hv,realForm,lengthSq_zero]
  have hp := lt_of_le_of_ne (lengthSq_nonneg v) (Ne.symm (mt (lengthSq_eq_zero v).mp hv))
  let a : ℂ := ((Real.sqrt (lengthSq v))⁻¹ : ℝ)
  have ha : ‖a‖^2 = (lengthSq v)⁻¹ := by
    unfold a
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),
      inv_pow,Real.sq_sqrt hp.le]
  have he := h (a • v) (by rw [lengthSq_smul,ha,inv_mul_cancel₀ hp.ne'])
  rwa [realForm_vector_smul,ha,inv_mul_le_iff₀ hp,mul_comm (lengthSq v)] at he

theorem RowRule.dominates [Nonempty T] (F : RowRule T (Fintype.card T + 1))
    (hb : B.IsHermitian) {a : ℝ} (ha : -(Fintype.card T : ℝ) * a ≤ B.trace.re)
    {t : ℝ} (h : ¬ B ≤ t • (1 : CMatrix T)) :
    Real.exp ((t-a)/2 - 3 * Fintype.card T) ≤
      ∑ j, F.weight j * Real.exp (realForm B (F.sample j)) := by
  have hx := mt (form_le_of_unit hb (t := t)) h
  push Not at hx
  obtain ⟨u,hu,he⟩ := hx
  exact (Real.exp_le_exp.mpr (by linarith : (t-a)/2 - 3 * Fintype.card T ≤
    (realForm B u - a)/2 - 3 * Fintype.card T)).trans (F.directional_lower hu B ha)

theorem directional_tail [Nonempty T] {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {M a : ℝ} {Z : Ω → CMatrix T}
    (hz : ∀ x, (Z x).IsHermitian) (ha : ∀ x, -(Fintype.card T : ℝ) * a ≤ (Z x).trace.re)
    (hm : ∀ u : T → ℂ, lengthSq u = 1 →
      Integrable (fun x => Real.exp (realForm (Z x) u)) μ ∧
      (∫ x, Real.exp (realForm (Z x) u) ∂μ) ≤ M) (t : ℝ) :
    μ.real {x | ¬ Z x ≤ t • (1 : CMatrix T)} ≤
      M * Real.exp (3 * Fintype.card T - (t-a)/2) := by
  obtain ⟨F⟩ := rowRule_exists T (Fintype.card T+1)
  let c := Real.exp ((t-a)/2 - 3 * Fintype.card T)
  let f (j : Fin F.size) (x : Ω) := F.weight j * Real.exp (realForm (Z x) (F.sample j))
  let g (x : Ω) := ∑ j, f j x
  have hi (j : Fin F.size) : Integrable (f j) μ :=
    (hm _ (F.unit j)).1.const_mul (F.weight j)
  have hg : Integrable g μ := integrable_finsetSum _ fun j _ => hi j
  have hp : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun x => Finset.sum_nonneg
    fun j _ => mul_nonneg (F.weight_nonneg _) (Real.exp_pos _).le
  have he : (∫ x, g x ∂μ) ≤ M := by
    unfold g
    rw [integral_finsetSum _ fun j _ => hi j]
    calc
      _ ≤ ∑ j, F.weight j * M := by
        refine Finset.sum_le_sum fun j _ => ?_
        unfold f
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hm _ (F.unit j)).2 (F.weight_nonneg j)
      _ = M := by rw [← Finset.sum_mul,F.weight_sum,one_mul]
  have hs : {x | ¬ Z x ≤ t • (1 : CMatrix T)} ⊆ {x | c ≤ g x} :=
    fun x hx => F.dominates (hz x) (ha x) hx
  refine (measureReal_mono hs).trans ?_
  have hh := (mul_meas_ge_le_integral_of_nonneg hp hg c).trans he
  rw [← neg_sub,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hh

end QuantumSwitch.Accuracy.Optimal.Shared
