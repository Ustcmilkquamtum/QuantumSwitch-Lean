import Accuracy.Optimal.Moments.Law

/-!
# The full matrix tests in Lemma S5.7

The first test uses all complex matrices. The transform below is complex
valued to match the determinant and exponential in the statement.
-/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Moments Lower Lower.Frame

variable {T X : Type} [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X]
  {R : WordAct T X} {F : (T × T → ℂ) → CMatrix X}

omit [DecidableEq T] [Fintype X] [DecidableEq X] in
theorem scale_complex {A : CMatrix X} (h : Expect F A) (a : ℂ) :
    Expect (fun x => a • F x) (a • A) := by
  refine ⟨fun i j => (h.int i j).const_mul a,?_⟩
  rw [← h.mean]
  ext
  simp [meanMat,integral_const_mul]

theorem single_sum (H : CMatrix T) :
    ∑ i, ∑ j, H i j • Matrix.single i j (1:ℂ) = H := by
  ext a b
  simp [Matrix.sum_apply,Matrix.single_apply,ite_and,eq_comm]

theorem generator_sum (R : WordAct T X) (H : CMatrix T) :
    ∑ i, ∑ j, H i j • R.unit i j = R.gen H := by
  simpa only [WordAct.unit,map_sum,map_smul] using congrArg R.gen (single_sum H)

theorem center_sum (H : CMatrix T) :
    ∑ i, ∑ j, H i j * center i j = Fintype.card T * H.trace := by
  simp [center,delta,Matrix.trace,Finset.mul_sum,mul_comm]

theorem first_linear (h : Law R F) (H : CMatrix T) :
    Expect (fun x => (H * collectiveK x).trace • F x)
      (R.gen H + (Fintype.card T * H.trace) • (1 : CMatrix X)) := by
  have e := Expect.sum Finset.univ fun i => Expect.sum Finset.univ fun j =>
    scale_complex (h.first i j) (H i j)
  simp only [smul_add,smul_smul,Finset.sum_add_distrib,← Finset.sum_smul,center_sum,
    generator_sum] at e
  rw [add_comm]
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply] using e

theorem complement_posDef {H : CMatrix T} (hh : H.IsHermitian) (hn : ‖H‖ < 1) :
    (1-H).PosDef := by
  have hl : H ≤ 1 := by
    refine (IsSelfAdjoint.le_algebraMap_norm_self H hh).trans ?_
    rw [Algebra.algebraMap_eq_smul_one]
    exact (smul_le_smul_of_nonneg_right hn.le zero_le_one).trans_eq (one_smul _ _)
  exact (sub_nonneg.mpr hl).posSemidef.posDef_iff_isUnit.mpr
    (isUnit_one_sub_of_norm_lt_one hn)

omit [DecidableEq T] in
theorem real_trace {H K : CMatrix T} (hh : H.IsHermitian) (hk : K.IsHermitian) :
    ((H*K).trace.re : ℂ) = (H*K).trace := by
  have ht : star (H*K).trace = (H*K).trace := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hk.eq,hh.eq,trace_mul_comm]
  apply_fun Complex.im at ht
  rw [Complex.star_def,Complex.conj_im] at ht
  exact Complex.ext (by simp) (by simp; linarith)

omit [Fintype X] [DecidableEq X] in
theorem real_smul_eq (r : ℝ) (A : CMatrix X) : r • A = (r:ℂ) • A := by ext; simp

theorem transform (h : Law R F) {H : CMatrix T} (hh : H.IsHermitian) (hn : ‖H‖ < 1) :
    Expect (fun x => Complex.exp (H * collectiveK x).trace • F x)
      (((1-H).det⁻¹)^Fintype.card T • R.act (1-H)⁻¹) := by
  have hd := complement_posDef hh hn
  have e := h.laplace _ hd
  have tr (x : T × T → ℂ) := real_trace hh (collectiveK_pos x).posSemidef.isHermitian
  simp only [tiltScore,sub_sub_cancel,real_smul_eq,Complex.ofReal_exp,tr,Complex.ofReal_pow,
    Complex.ofReal_inv,← Complex.eq_coe_norm_of_nonneg hd.det_pos.le] at e
  exact e

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
