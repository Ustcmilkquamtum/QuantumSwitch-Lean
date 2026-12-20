import Paper.Lower.Environment.Window
import Paper.Lower.Pattern.Tagged
import QuantumSwitch.Gaussian.ColumnTransfer

/-! # S3.8. A common Haar event for all adaptive circuits -/

open QIT MeasureTheory Matrix QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Haar (cols)
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Paper.Lower.Environment

variable {T : Register} {R : Type} [Fintype R] [DecidableEq R] (ι : T ↪ T × R)

theorem row_closed (C : ℝ) :
    IsClosed {U : Haar.Frame (T × R) | RowBound (Pattern.block (cols ι U)) C} := by
  let f := fun (u : R → ℂ) (U : Haar.Frame (T × R)) => Gaussian.mix (cols ι U) u
  have he : {U : Haar.Frame (T × R) | RowBound (Pattern.block (cols ι U)) C} =
      ⋂ u : {u : R → ℂ // weight u ≤ 1}, {U | ‖f u.val U‖^2 ≤ C / Fintype.card R} := by
    ext U
    rw [Set.mem_iInter]
    exact ⟨fun h u => h u.val u.property,fun h u hu => h ⟨u,hu⟩⟩
  rw [he]
  exact isClosed_iInter fun u => isClosed_le
    (((Gaussian.mix_continuous u.val).comp (Haar.continuous_cols ι)).norm.pow 2) continuous_const

theorem haar_measurable (C : ℝ) :
    MeasurableSet {U : Haar.Frame (T × R) |
      ¬(RowBound (Pattern.block (cols ι U)) C ∧ ColumnBound (Pattern.block (cols ι U)) C)} :=
  ((row_closed ι C).inter (Gaussian.column_closed (creation R) ι C)).measurableSet.compl

variable [Nonempty T] [Nonempty R]

theorem haar_bad (hr : 1000 ≤ Fintype.card R) (hk : Fintype.card R ≤ Fintype.card T)
    {C : ℝ} (hC : 65536 ≤ C) :
    unitaryHaarMeasure.real {U : Haar.Frame (T × R) |
      ¬(RowBound (Pattern.block (cols ι U)) C ∧ ColumnBound (Pattern.block (cols ι U)) C)} ≤
        C * Real.exp (-(Fintype.card T:ℝ)) := by
  have h₁ := Gaussian.row_tail ι hr hk
  have h₂ := Gaussian.pack_tail (creation R) ι (creation_norm R) (by simp) hr hk
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans ?_))
  · intro U hu
    by_contra hh
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at hh
    apply hu
    constructor
    · intro u hu'
      exact (hh.1 u).trans ((mul_le_of_le_one_right (by positivity) hu').trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    · exact hh.2.trans hC
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end QuantumSwitch.Paper.Lower.Environment
