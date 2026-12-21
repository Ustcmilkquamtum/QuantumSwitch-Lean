import Accuracy.Optimal.Shared.TiltLink
import Accuracy.Optimal.Moments.Law
import Accuracy.Optimal.Moments.Compression
import Accuracy.Optimal.Shared.ProgramSymbol

/-! # Testing one signed block by a two-dimensional perturbation -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Signed
open Lower Lower.Frame Moments Precision Gaussian

variable {k : ℕ} {c d : Bit} {t : ℝ}

def probe (a : Axes k) (c d : Bit) (t : ℝ) : CMatrix (Data k) :=
  1 - t • (a.line c d + a.line d c)

theorem probe_eq (a : Axes k) (c d : Bit) (t : ℝ) :
    probe a c d t = 1 - tiltLink c d (a.dir c) (a.dir d) t := by
  rw [probe,← Axes.line_adj a c d,line_off_eq]
  rfl

theorem probe_factor (a : Axes k) (h : c ≠ d) (t : ℝ) :
    probe a c d t = a.shift c d (-t) * damp (a.axis c) (t^2) * a.shift d c (-t) := by
  have he : damp (a.axis c) (t^2) = 1 - t^2 • a.line c c := rfl
  rw [probe,he]
  simp only [Axes.shift,Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,Axes.line_mul,
    ite_eq_right h,ite_eq_right h.symm,ite_true,Matrix.zero_mul,smul_sub,smul_zero,smul_smul,
    ← sq,neg_sq,smul_add]
  simp only [neg_smul]
  abel

theorem probe_det (a : Axes k) (h : c ≠ d) (t : ℝ) :
    (probe a c d t).det = ((1-t^2:ℝ):ℂ) := by
  rw [probe_factor a h,Matrix.det_mul,Matrix.det_mul,Axes.shift,Axes.shift,a.line_det h,
    a.line_det h.symm,one_mul,mul_one,damp_det,show lengthSq (a.axis c) = 1 from
      a.axis_norm c,mul_one]

theorem probe_positive (a : Axes k) (h : c ≠ d) (ht : t^2 < 1) :
    (probe a c d t).PosDef := by
  have hp : (probe a c d t).PosSemidef := by
    rw [probe_factor a h,← Axes.shift_adj a d c]
    exact (damp_posDef (a.axis_norm c).le (sq_nonneg _) ht).posSemidef.conjTranspose_mul_mul_same _
  exact hp.posDef_iff_det_ne_zero.mpr (by rw [probe_det a h]; exact_mod_cast (sub_pos.mpr ht).ne')

theorem probe_score (a : Axes k) (x : Sample k) (c d : Bit) (t : ℝ) :
    tiltScore (probe a c d t) x = 2*t*a.moment x c d := by
  rw [tiltScore,probe,sub_sub_cancel,Matrix.smul_mul,Matrix.add_mul,Matrix.trace_smul,
    Matrix.trace_add,a.trace_line,a.trace_line,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.add_re]
  change t*(a.moment x d c + a.moment x c d) = _
  rw [a.moment_symm x d c]
  ring

theorem probe_size (a : Axes k) (h : c ≠ d) (ht : 0 ≤ t) (hb : t ≤ 1/2) :
    (‖(probe a c d t).det‖⁻¹)^Fintype.card (Data k) ≤ Real.exp (2*k) := by
  have hi : 1/2 ≤ 1-t^2 := by nlinarith
  have hd : ‖(probe a c d t).det‖⁻¹ ≤ Real.exp 1 := by
    rw [probe_det a h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),
      inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [Real.add_one_le_exp 1]
  refine (pow_le_pow_left₀ (by positivity) hd _).trans_eq ?_
  rw [← Real.exp_nat_mul]
  simp [Data,Bit,Fintype.card_prod]

end QuantumSwitch.Accuracy.Optimal.Shared.Signed
