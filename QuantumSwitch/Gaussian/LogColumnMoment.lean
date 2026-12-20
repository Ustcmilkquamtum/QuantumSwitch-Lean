import QuantumSwitch.Gaussian.LogMoment
import QuantumSwitch.Gaussian.BlockTrace

/-!
# The normalized Gaussian column and its Wick comparison

For every positive integer moment the Wick sum for the column of
contractions is at most the memory dimension times the ordinary square
Wishart moment. Both factors in the normalization are explicit.
-/

open Matrix MeasureTheory Finset Equiv
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {L K R : Type} [Fintype L] [DecidableEq L] [Nonempty L]
    [Fintype K] [DecidableEq K] [Nonempty K] [Fintype R] [DecidableEq R] [Nonempty R]
    (A : R → Matrix L L ℂ) {p : ℕ}

/-- The blocks of the array have unit variance. A block of H is scaled by
1/√d, and the column sum of these blocks is scaled by a further 1/√r. -/
def normalizedColumn (x : Draw K R) :=
  (Real.sqrt ((Fintype.card K:ℝ)*Fintype.card R))⁻¹ • column A x

def columnPower (p : ℕ) (x : Draw K R) :=
  (((normalizedColumn A x)ᴴ * normalizedColumn A x)^p).trace.re

omit [Nonempty K] [Nonempty R] [Nonempty L] [DecidableEq R] in
theorem column_power_scale (x : Draw K R) (p : ℕ) :
    columnPower A p x =
      ((Fintype.card K:ℝ)*Fintype.card R)⁻¹ ^ p * (blockTrace A p x).re := by
  rw [columnPower,normalizedColumn,Matrix.conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,inv_pow,
    Real.sq_sqrt (by positivity),smul_pow,Matrix.trace_smul]
  simp only [blockTrace,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

omit [Nonempty R] [Nonempty K] [Nonempty L] [DecidableEq R] in
theorem column_power_integrable (K : Type) [Fintype K] [DecidableEq K] (hp : 0 < p) :
    Integrable (columnPower A p) (standard ((K × R) × K)) := by
  rw [show columnPower A p (K := K) = _ from funext (fun x => column_power_scale A x p)]
  exact (column_integrable A K hp).re.const_mul _

omit [Nonempty K] [Nonempty R] in
theorem column_wick_raw (K : Type) [Fintype K] [DecidableEq K]
    (hp : 0 < p) (ha : ∀ i, ‖A i‖ ≤ 1) :
    (∫ x, (blockTrace A p x).re ∂standard ((K × R) × K)) ≤
      (Fintype.card R:ℝ)^p * (Fintype.card L *
        ∫ x, (wishart p x).re ∂standard (K × K)) := by
  let k := Fintype.card K
  let l := Fintype.card L
  have he : (∫ x, (blockTrace A p x).re ∂standard ((K × R) × K)) =
      (∫ x, blockTrace A p x ∂standard ((K × R) × K)).re :=
    integral_re (column_integrable A K hp)
  rw [he,column_mean A K hp,loop_moment K hp,Finset.mul_sum,Finset.mul_sum]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine sum_le_sum fun σ _ => (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => l * loops k σ) (fun i _ => ?_)).trans_eq
    (by simp [k,l])
  rw [norm_mul,← loops_cast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (loops_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (pair_control A ha _ _) (loops_nonneg _ _)

omit [Nonempty K] in
/-- Equation (qe-wick) for all contractions on a finite memory space. -/
theorem column_wick (K : Type) [Fintype K] [DecidableEq K]
    (hp : 0 < p) (ha : ∀ i, ‖A i‖ ≤ 1) :
    (∫ x, columnPower A p x ∂standard ((K × R) × K)) ≤
      Fintype.card L * ∫ x, ((sampleCovariance x)^p).trace.re ∂standard (K × K) := by
  simp_rw [column_power_scale,covariance_trace]
  rw [integral_const_mul,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (column_wick_raw A K hp ha) (by positivity)).trans_eq ?_
  rw [mul_inv,mul_pow,← mul_assoc, mul_assoc _ ((Fintype.card R:ℝ)⁻¹^p),← mul_pow,
    inv_mul_cancel₀ (by positivity),one_pow,mul_one]
  ring

/-- The degree d form of the comparison, with the constant 80. -/
theorem column_moment_d (K : Type) [Fintype K] [DecidableEq K] [Nonempty K]
    (ha : ∀ i, ‖A i‖ ≤ 1) :
    (∫ x, columnPower A (Fintype.card K) x ∂standard ((K × R) × K)) ≤
      (Fintype.card L:ℝ) * (Fintype.card K * 80^Fintype.card K) :=
  (column_wick A K Fintype.card_pos ha).trans
    (mul_le_mul_of_nonneg_left (single_net_moment K Fintype.card_pos le_rfl) (by positivity))

end QuantumSwitch.Gaussian
