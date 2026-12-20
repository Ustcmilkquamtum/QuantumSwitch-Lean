import Paper.Lower.Environment.Random
import QuantumSwitch.Gaussian.LogColumn

/-! # The exterior creation column with the trace degree prescribed in S3.8 -/

open QIT MeasureTheory Matrix QuantumSwitch.Gaussian
open QuantumSwitch.Haar (cols)
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Paper.Lower.Environment

variable {T : Register} {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    (ι : T ↪ T × R)

/-- The comparison to one ordinary Wishart matrix, before selecting h. -/
theorem exterior_wick (T : Register) (R : Type) [Fintype R] [DecidableEq R] [Nonempty R]
    {h : ℕ} (hp : 0 < h) :
    (∫ x, columnPower (creation R) h x ∂standard ((T × R) × T)) ≤
      2^Fintype.card R * ∫ x, ((sampleCovariance x)^h).trace.re ∂standard (T × T) := by
  simpa using column_wick (creation R) T hp (creation_norm R)

variable [Nonempty T]

theorem exterior_moment (T : Register) [Nonempty T] (R : Type)
    [Fintype R] [DecidableEq R] [Nonempty R] :
    (∫ x, columnPower (creation R) (Fintype.card T) x ∂standard ((T × R) × T)) ≤
      2^Fintype.card R * (Fintype.card T * 80^Fintype.card T) := by
  simpa using column_moment_d (creation R) T (creation_norm R)

theorem exterior_tail (hk : Fintype.card R ≤ Fintype.card T) {t : ℝ} (ht : 0 < t) :
    (standard ((T × R) × T)).real {x | t < ‖normalizedColumn (creation R) x‖} ≤
      (Fintype.card T:ℝ) * (160 / t^2)^Fintype.card T :=
  column_tail_160 _ T (creation_norm R) (by simp) hk ht

theorem exterior_polar (hr : 1000 ≤ Fintype.card R) (hk : Fintype.card R ≤ Fintype.card T) :
    unitaryHaarMeasure.real {U : Haar.Frame (T × R) |
      ¬ColumnBound (Pattern.block (cols ι U)) 5184} ≤ 3 * Real.exp (-(Fintype.card T:ℝ)) :=
  pack_tail_d _ ι (creation_norm R) (by simp) hr hk

theorem haar_bad_d (hr : 1000 ≤ Fintype.card R) (hk : Fintype.card R ≤ Fintype.card T)
    {C : ℝ} (hC : 5184 ≤ C) :
    unitaryHaarMeasure.real {U : Haar.Frame (T × R) |
      ¬(RowBound (Pattern.block (cols ι U)) C ∧ ColumnBound (Pattern.block (cols ι U)) C)} ≤
        6 * Real.exp (-(Fintype.card T:ℝ)) := by
  have h₁ := Gaussian.row_tail ι hr hk
  have h₂ := exterior_polar ι hr hk
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring)))
  intro U hu
  by_contra hh
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at hh
  apply hu
  constructor
  · intro u hu'
    exact (hh.1 u).trans ((mul_le_of_le_one_right (by positivity) hu').trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity)))
  · exact LE.le.trans hh.2 hC

end QuantumSwitch.Paper.Lower.Environment
