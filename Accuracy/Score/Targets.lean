import Accuracy.Score.Center

/-! # The target scores, retaining the finite-dimensional trace correction -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Gaussian
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def erasure (p : ℝ) (x : Raw I) : CMatrix I :=
  ((p : ℂ) / 2) • ((3 : ℂ) • (1 : CMatrix I) + scaled x + (scaled x)ᴴ)

def success (p : ℝ) (x : Raw I) : CMatrix I := 1 - erasure p x

def target (p w : ℝ) (x : Raw I) : CMatrix I :=
  ((w : ℂ) / Fintype.card I) • center (erasure p x)ᵀ

def flagTarget (p : ℝ) (x : Raw I) : CMatrix I :=
  ((p : ℂ) / Fintype.card I) • (scaled x)ᵀ

omit [Nonempty I] in
theorem erasure_jet (p : ℝ) (x : Raw I) :
    Jet x (erasure p) (fun i j => ((p : ℂ) / 2) • Matrix.single i j 1) := by
  unfold erasure
  simpa only [zero_add, add_zero] using
    (((Jet.const x ((3 : ℂ) • (1 : CMatrix I))).add (Jet.raw x)).add
      (Jet.rawAdjoint x)).smul ((p : ℂ) / 2)

omit [Nonempty I] in
theorem success_jet (p : ℝ) (x : Raw I) :
    Jet x (success p) (fun i j => ((-p : ℂ) / 2) • Matrix.single i j 1) := by
  unfold success
  simpa only [zero_sub, neg_div, neg_smul] using
    (Jet.const x 1).sub (erasure_jet p x)

omit [Nonempty I] in
theorem smooth_target (p w : ℝ) : Smooth (target (I := I) p w) :=
  (((erasure_jet p (0 : Raw I)).transpose.center).smul _).smooth

omit [Nonempty I] in
theorem smooth_flagTarget (p : ℝ) : Smooth (flagTarget (I := I) p) :=
  ((Jet.raw (0 : Raw I)).transpose.smul _).smooth

theorem flagTarget_score (p : ℝ) (x : Raw I) : score (flagTarget p) x = p := by
  unfold flagTarget
  rw [(((Jet.raw x).transpose).smul ((p : ℂ) / Fintype.card I)).score_eq]
  simp only [Matrix.smul_apply, Matrix.transpose_apply, Matrix.single_apply, ite_true, and_self, smul_eq_mul,
    mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_cancel₀ _ hn]
  simp [Complex.mul_re]

omit [Nonempty I] in
theorem center_single (i j : I) :
    center (Matrix.single i j (1 : ℂ))ᵀ j i =
      1 - if i = j then 1 / (Fintype.card I : ℂ) else 0 := by
  by_cases hij : i = j
  · subst j
    simp [center, scalar, Matrix.trace_single_eq_same]
  simp [center, scalar, hij, Ne.symm hij]

theorem target_score (p w : ℝ) (x : Raw I) :
    score (target p w) x = (w * p / 2) * (1 - 1/(Fintype.card I : ℝ)^2) := by
  unfold target
  rw [((erasure_jet p x).transpose.center.smul ((w : ℂ) / Fintype.card I)).score_eq]
  simp only [Matrix.transpose_smul, center_smul, Matrix.smul_apply, smul_eq_mul, center_single,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have he : ((w : ℂ) / Fintype.card I * (p / 2 * ((Fintype.card I : ℂ) *
      (Fintype.card I * 1) - Fintype.card I * (1/Fintype.card I)))) =
      ((w / Fintype.card I * (p / 2 * ((Fintype.card I : ℝ) *
      (Fintype.card I * 1) - Fintype.card I * (1/Fintype.card I))) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [he, Complex.ofReal_re]
  field_simp


end QuantumSwitch.Accuracy.Score
