import Accuracy.Score.Wirtinger.Ideal
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import QuantumSwitch.Gaussian.BlockNorm

/-!
# The score matrix in the Gaussian realization

We work with the product of the score and the nonnegative cutoff, so
that the bound is uniform even where the cutoff tends to zero. The
unweighted score is defined to be zero on the whole zero set.
-/

open Matrix QIT QuantumSwitch.Gaussian MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {p : ℝ} (u : Cutoff I)

theorem center_norm (G : CMatrix I) : ‖center G‖ ≤ 2 * ‖G‖ := by
  have ht : ‖G.trace‖ ≤ (Fintype.card I : ℝ) * ‖G‖ := by
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => entry_control G i i)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  refine (norm_sub_le G (scalar G)).trans ?_
  rw [scalar, norm_smul, norm_one, mul_one, norm_div, Complex.norm_natCast]
  linarith [(div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card I)).mpr
    (ht.trans_eq (mul_comm _ _))]

def factor (I : Type) [Fintype I] (p : ℝ) : ℂ :=
  (-2:ℂ) / ((p:ℂ) * σ I * Fintype.card I)

omit [DecidableEq I] in
theorem factor_cancel (I : Type) [Fintype I] [Nonempty I] (hp : 0 < p) :
    factor I p * ((σ I:ℂ) * ((-p:ℂ)/2) * (Fintype.card I:ℂ)) = 1 := by
  have hp' : (p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hσ : (σ I:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (σ_pos I).ne'
  unfold factor
  field_simp

def weighted (p : ℝ) (x : Raw I) := factor I p • center (u.densityScore x)

def S (p : ℝ) (x : Raw I) := (u.g x)⁻¹ • weighted u p x

theorem S_trace (p : ℝ) (x : Raw I) : (S u p x).trace = 0 := by
  simp only [S, weighted, Matrix.trace_smul, center_traceless, smul_zero]

theorem S_zero (p : ℝ) (x : Raw I) (h : u.g x = 0) : S u p x = 0 := by
  simp [S,h]

theorem flat_zero (x : Raw I) (h : u.g x = 0) : fderiv ℝ u.g x = 0 := by
  have hF : u.F (array x) = 0 := Complex.ofReal_eq_zero.mp h
  have hm : IsLocalMin u.F (array x) := by
    refine Eventually.of_forall fun y => ?_
    exact hF.le.trans (u.bounds y).1
  have he := Complex.ofRealCLM.hasFDerivAt.comp x
    ((u.smooth.differentiable (by simp) (array x)).hasFDerivAt.comp x
      (reshape I).hasFDerivAt)
  change fderiv ℝ (Complex.ofRealCLM ∘ u.F ∘ array) x = 0
  rw [he.fderiv, hm.fderiv_eq_zero]
  simp

theorem density_zero (x : Raw I) (h : u.g x = 0) : u.densityScore x = 0 := by
  ext i j
  simp [Cutoff.densityScore, Cutoff.grad, wir, flat_zero u x h, h]

theorem S_weighted (p : ℝ) (x : Raw I) : u.g x • S u p x = weighted u p x := by
  by_cases h : u.g x = 0
  · simp [h, weighted, density_zero u x h, center, scalar]
  exact smul_inv_smul₀ h _

theorem weighted_bound (hp : 0 < p) (x : Raw I) : ‖weighted u p x‖ ≤ 2048 / p := by
  have hr := root_pos I
  have hd : ‖u.densityScore x‖ ≤ 16 * root I := by
    by_cases hx : x ∈ tsupport u.g
    · exact u.score_bound x hx
    rw [u.off x hx, norm_zero]
    positivity
  rw [weighted, norm_smul, factor, norm_div, norm_neg, Complex.norm_ofNat, norm_mul, norm_mul,
    Complex.norm_natCast, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg (σ_pos I).le, mul_assoc p, σ_mul_card]
  refine (mul_le_mul_of_nonneg_left (center_norm _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
    (by positivity)).trans_eq ?_
  field_simp
  ring

theorem S_bound (hp : 0 < p) (x : Raw I) : u.F (array x) * ‖S u p x‖ ≤ 2048 / p := by
  have h := weighted_bound u hp x
  rw [← S_weighted, norm_smul, Cutoff.g, Complex.norm_real, Real.norm_of_nonneg (u.bounds _).1] at h
  exact h

end QuantumSwitch.Accuracy.Score.Wirtinger
