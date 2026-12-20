import QuantumSwitch.Gaussian.LogColumnTail
import QuantumSwitch.Gaussian.ColumnTransfer

/-! # Gaussian-to-polar transfer for the degree-d column estimate -/

open Matrix MeasureTheory Real QIT QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Gaussian

variable {L K R : Type} [Fintype L] [DecidableEq L] [Nonempty L]
    [Fintype K] [DecidableEq K] [Nonempty K] [Fintype R] [DecidableEq R] [Nonempty R]
    (A : R → Matrix L L ℂ) (ι : K ↪ K × R)

omit [DecidableEq R] [Nonempty K] [Nonempty L] [Nonempty R] in
theorem normalized_column_norm (x : Draw K R) :
    ‖normalizedColumn A x‖^2 = ‖column A x‖^2 / ((Fintype.card K:ℝ) * Fintype.card R) := by
  rw [normalizedColumn,norm_smul,mul_pow,Real.norm_of_nonneg (by positivity),
    inv_pow,Real.sq_sqrt (by positivity),div_eq_inv_mul]

omit [DecidableEq R] [Nonempty K] [Nonempty R] in
theorem normalized_column_bound (x : Draw K R) (B : Matrix K K ℂ)
    {t : ℝ} (hx : ‖normalizedColumn A x‖ ≤ t)
    (hb : ‖B‖^2 ≤ 4 / Fintype.card (K × R)) :
    ‖pack A (opBlock (array x * B))‖^2 ≤ 4*t^2 := by
  rw [pack_right]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) 2).trans ?_
  have he := matrix_l2_opNorm_kronecker (1 : Matrix L L ℂ) B
  simp only [Matrix.kronecker,norm_one,one_mul] at he
  rw [he,mul_pow]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_
  rw [Fintype.card_prod,Nat.cast_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (by norm_num : (0:ℝ) ≤ 4))
  rw [normalized_column_norm,column]
  exact le_of_eq (by ring)

theorem pack_tail_160 (ha : ∀ i, ‖A i‖ ≤ 1) (hl : Fintype.card L ≤ 2^Fintype.card R)
    (hk : Fintype.card R ≤ Fintype.card K) {t : ℝ} (ht : 0 < t) :
    unitaryHaarMeasure.real {U : Frame (K × R) |
      ¬ ‖pack A (opBlock (cols ι U))‖^2 ≤ 4*t^2} ≤
      (Fintype.card K:ℝ)*(160/t^2)^Fintype.card K +
        radiusTail (Fintype.card K * Fintype.card R) (Fintype.card K) := by
  refine le_trans (transfer ι _ (column_closed A ι _).measurableSet.compl
    {x | t < ‖normalizedColumn A x‖} ?_) ?_
  · intro U x hx B he hb
    apply not_not.mpr
    change ‖pack A (opBlock (cols ι U))‖^2 ≤ 4*t^2
    rw [he]
    exact normalized_column_bound A x B (le_of_not_gt hx) hb
  rw [Fintype.card_prod]
  exact add_le_add_left (column_tail_160 A K ha hl hk ht) _

theorem column_rate_160 (d : ℕ) :
    (d:ℝ)*(160/36^2)^d ≤ exp (-(d:ℝ)) := by
  have h : (d:ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self : d < 2^d).le
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [← mul_pow,show -(d:ℝ) = d*(-1:ℝ) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) ((by norm_num : (2:ℝ)*(160/36^2) ≤ 1/4).trans
    exp_neg_one_lower) _

/-- The numerical choice t = 36 gives absolute constants in (qe-column). -/
theorem pack_tail_d (ha : ∀ i, ‖A i‖ ≤ 1) (hl : Fintype.card L ≤ 2^Fintype.card R)
    (hr : 1000 ≤ Fintype.card R) (hk : Fintype.card R ≤ Fintype.card K) :
    unitaryHaarMeasure.real {U : Frame (K × R) |
      ¬ ‖pack A (opBlock (cols ι U))‖^2 ≤ 5184} ≤ 3 * exp (-(Fintype.card K:ℝ)) := by
  rw [show (5184:ℝ) = 4*36^2 by norm_num]
  refine (pack_tail_160 A ι ha hl hk (by norm_num : (0:ℝ) < 36)).trans ?_
  exact (add_le_add (column_rate_160 _) (rate_radius hr)).trans_eq (by ring)

end QuantumSwitch.Gaussian
