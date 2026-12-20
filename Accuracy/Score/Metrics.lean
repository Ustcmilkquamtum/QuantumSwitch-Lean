import Accuracy.Score.Targets

/-! # The physical erasure and success metrics throughout the cutoff -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Gaussian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]

theorem real_smul {A B : Type} (r : ℝ) (M : Matrix A B ℂ) : (r : ℂ) • M = r • M := by
  ext i j
  simp [Complex.real_smul]

theorem interval {A : CMatrix I} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1) :
    -1 ≤ A ∧ A ≤ 1 := by
  let _ : CStarAlgebra (CMatrix I) := {}
  have h : algebraMap ℝ (CMatrix I) ‖A‖ ≤ 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    simpa using smul_le_smul_of_nonneg_right hn (zero_le_one' (CMatrix I))
  exact ⟨(neg_le_neg h).trans (IsSelfAdjoint.neg_algebraMap_norm_le_self _ ha),
    (IsSelfAdjoint.le_algebraMap_norm_self _ ha).trans h⟩

theorem erasure_real (p : ℝ) (x : Raw I) :
    erasure p x = (p / 2) • ((3 : ℝ) • (1 : CMatrix I) + (scaled x + (scaled x)ᴴ)) := by
  rw [erasure, ← real_smul (p/2), ← real_smul 3, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_ofNat, add_assoc]

theorem erasure_bounds {p : ℝ} (hp : 0 ≤ p) {x : Raw I} (hx : ‖scaled x‖ ≤ 1/2) :
    p • (1 : CMatrix I) ≤ erasure p x ∧ erasure p x ≤ (2 * p) • (1 : CMatrix I) := by
  obtain ⟨hl,hu⟩ := interval (A := scaled x + (scaled x)ᴴ)
    (by rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm])
    ((norm_add_le _ _).trans (by rw [l2_opNorm_conjTranspose]; linarith))
  have ht : 0 ≤ p/2 := by positivity
  rw [erasure_real]
  constructor
  · refine le_trans ?_ (smul_le_smul_of_nonneg_left (add_le_add_right hl _) ht)
    rw [← sub_eq_add_neg, show (3 : ℝ) • (1 : CMatrix I) - 1 = (3-1 : ℝ) • (1 : CMatrix I) by
      rw [sub_smul, one_smul], smul_smul]
    exact (congrArg (· • (1 : CMatrix I)) (by ring : p = p/2 * (3-1))).le
  · refine (smul_le_smul_of_nonneg_left (add_le_add_right hu _) ht).trans ?_
    rw [show (3 : ℝ) • (1 : CMatrix I) + 1 = (3+1 : ℝ) • (1 : CMatrix I) by
      rw [add_smul, one_smul], smul_smul]
    exact (congrArg (· • (1 : CMatrix I)) (by ring : p/2 * (3+1) = 2*p)).le

theorem success_lower {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/4)
    {x : Raw I} (hx : ‖scaled x‖ ≤ 1/2) :
    (1/2 : ℝ) • (1 : CMatrix I) ≤ success p x := by
  rw [success, le_sub_iff_add_le]
  refine (add_le_add_right (erasure_bounds hp hx).2 _).trans ?_
  rw [← add_smul]
  simpa using smul_le_smul_of_nonneg_right (by linarith : 1/2 + 2*p ≤ 1)
    (zero_le_one' (CMatrix I))

omit [Fintype I] in
theorem positive_definite {p : ℝ} (hp : 0 < p) {A : CMatrix I}
    (hA : p • (1 : CMatrix I) ≤ A) : A.PosDef := by
  simpa using (Matrix.PosDef.one.smul hp).add_posSemidef (Matrix.le_iff.mp hA)

theorem erasure_posDef {p : ℝ} (hp : 0 < p) {x : Raw I} (hx : ‖scaled x‖ ≤ 1/2) :
    (erasure p x).PosDef :=
  positive_definite hp (erasure_bounds hp.le hx).1

theorem success_posDef {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/4)
    {x : Raw I} (hx : ‖scaled x‖ ≤ 1/2) :
    (success p x).PosDef :=
  positive_definite (by norm_num) (success_lower hp hq hx)

end QuantumSwitch.Accuracy.Score
