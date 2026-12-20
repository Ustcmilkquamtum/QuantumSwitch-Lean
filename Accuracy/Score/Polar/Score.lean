import Accuracy.Score.Polar.Coordinates
import Accuracy.Score.Polar.Dual
import Accuracy.Score.Wirtinger.Field

/-!
# The physical score given by the centered transpose of the gradient

The density is differentiated as a real function of Hermitian coordinates.
The two real directions in the Wirtinger derivative recover the full
complex matrix direction of the lifted Gram map.
-/

open Matrix QIT MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I]
    {p q : ℝ} {f : Herm I → ℝ} {K : CMatrix I}

def flatDensity (p q : ℝ) (f : Herm I → ℝ) (K : CMatrix I) := q * f (H p K)

theorem flatDensity_smooth (p q : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (flatDensity p q f) :=
  contDiff_const.mul (hf.comp (H_smooth p))

theorem H_deriv (p : ℝ) (K V : CMatrix I) :
    (fderiv ℝ (H p) K V).val = -p⁻¹ • fderiv ℝ Wirtinger.gram K V := by
  have hh := (incl I).hasFDerivAt.comp K ((H_smooth p).differentiable (by simp) K).hasFDerivAt
  have hd := (((Wirtinger.gram_diff K).hasFDerivAt.const_sub (1:CMatrix I)).sub_const
    ((3*p/2) • (1:CMatrix I))).const_smul p⁻¹
  change ((incl I).comp (fderiv ℝ (H p) K)) V = _
  rw [← hh.fderiv]
  refine (congrArg (fun L : CMatrix I →L[ℝ] CMatrix I => L V) hd.fderiv).trans ?_
  change p⁻¹ • -(fderiv ℝ Wirtinger.gram K V) = _
  rw [smul_neg,neg_smul]

theorem flat_deriv (hf : ContDiff ℝ 1 f) (p q : ℝ) (K V : CMatrix I) :
    (fderiv ℝ (flatDensity p q f) K V : ℂ) =
      (-q/p : ℂ) * (grad f (H p K) * fderiv ℝ Wirtinger.gram K V).trace := by
  have hd := (((hf.differentiable one_ne_zero (H p K)).hasFDerivAt.comp K
    ((H_smooth p).differentiable (by simp) K).hasFDerivAt)).const_mul q
  have hr : fderiv ℝ (flatDensity p q f) K V =
      q * fderiv ℝ f (H p K) (fderiv ℝ (H p) K V) :=
    congrArg (fun L => L V) hd.fderiv
  rw [hr,Complex.ofReal_mul,← grad_eval,H_deriv,mul_smul_comm,Matrix.trace_smul,
    Complex.real_smul]
  push_cast
  ring

theorem scalarD_formula (hf : ContDiff ℝ 1 f) (p q : ℝ) (hk : IsUnit K) (B : CMatrix I) :
    scalarD (flatDensity p q f) K (Wirtinger.lift K B) =
      (-q/p:ℂ) * (grad f (H p K) * B).trace := by
  have he := congrArg (fun X => (grad f (H p K) * X).trace) (Wirtinger.gram_lift hk B)
  rw [Wirtinger.D_apply,mul_smul_comm,Matrix.trace_smul,Matrix.mul_sub,
    Matrix.trace_sub,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,smul_eq_mul] at he
  rw [scalarD,flat_deriv hf,flat_deriv hf,← he]
  ring

theorem dual_formula (hf : ContDiff ℝ 1 f) (p q : ℝ) (hk : IsUnit K) :
    dual (flatDensity p q f) K =
      ((q:ℂ) / ((Fintype.card I:ℂ) * p)) • center (grad f (H p K))ᵀ := by
  simp only [dual, scalarD_formula hf p q hk, mul_smul, ← Finset.smul_sum,
    Wirtinger.gradient]
  rw [smul_smul]
  congr 1
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

def score (p : ℝ) (f : Herm I → ℝ) (K : CMatrix I) : CMatrix I :=
  ((Fintype.card I : ℂ) * p * f (H p K))⁻¹ • center (grad f (H p K))ᵀ

theorem score_trace [Nonempty I] (p : ℝ) (f : Herm I → ℝ) (K : CMatrix I) :
    (score p f K).trace = 0 := by
  rw [score,Matrix.trace_smul,Wirtinger.center_traceless,smul_zero]

theorem grad_zero (hn : ∀ Y, 0 ≤ f Y) {Y : Herm I} (h : f Y = 0) : grad f Y = 0 := by
  have hm : IsLocalMin f Y := Eventually.of_forall fun V => h.le.trans (hn V)
  ext i j
  simp [grad,hm.fderiv_eq_zero,represent,extension]

theorem score_weighted (hn : ∀ Y, 0 ≤ f Y) (p q : ℝ) (K : CMatrix I) :
    (flatDensity p q f K : ℂ) • score p f K =
      ((q:ℂ) / ((Fintype.card I:ℂ) * p)) • center (grad f (H p K))ᵀ := by
  by_cases hz : f (H p K) = 0
  · simp [flatDensity, hz, grad_zero hn hz,center,scalar]
  rw [flatDensity,Complex.ofReal_mul,score,smul_smul]
  congr 1
  rw [_root_.mul_inv_rev,←mul_assoc,mul_assoc (q:ℂ),mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hz),
    mul_one,div_eq_mul_inv]

theorem measurable_score [Nonempty I] {p : ℝ} (hf : ContDiff ℝ 1 f) :
    Measurable (score p f) := by
  have h := (H_smooth (I := I) p).continuous
  have hg : Continuous (fun K => center (grad f (H p K))ᵀ) :=
    (centering I).toContinuousLinearMap.continuous.comp ((grad_continuous hf).comp h).matrix_transpose
  exact ((measurable_const.mul (Complex.continuous_ofReal.comp
    (hf.continuous.comp h)).measurable).inv).smul hg.measurable

theorem score_bound [Nonempty I] (hp : 0 < p) (hq : 0 < q) (hn : ∀ Y, 0 ≤ f Y) (K : CMatrix I) :
    flatDensity p q f K * ‖score p f K‖ ≤
      2 / ((Fintype.card I:ℝ) * p) * (q * ‖grad f (H p K)‖) := by
  have hh : 0 ≤ flatDensity p q f K := mul_nonneg hq.le (hn _)
  have ht : ‖(grad f (H p K))ᵀ‖ ≤ ‖grad f (H p K)‖ := by
    by_cases he : grad f (H p K) = 0
    · simp [he]
    exact opNorm_transpose_le (norm_pos_iff.mpr he) le_rfl
  rw [← Real.norm_of_nonneg hh, ← Complex.norm_real, ← norm_smul,score_weighted hn,
    norm_smul,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hp.le,Real.norm_of_nonneg hq.le]
  refine (mul_le_mul_of_nonneg_left (Wirtinger.center_norm _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num))
    (by positivity)).trans_eq ?_
  ring

end QuantumSwitch.Accuracy.Score.Polar
