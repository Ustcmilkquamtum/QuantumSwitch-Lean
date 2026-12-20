import QuantumSwitch.Gaussian.TestBound
import QuantumSwitch.Gaussian.SmallSet

/-! # A conditional Haar tail for the supremum over both input rotations -/

open QIT Matrix MeasureTheory QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K R : Type} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
  [Nonempty K] [Nonempty R] (ι : K ↪ K × R)

def capLevel (K R : Type) [Fintype K] [Fintype R] : ℝ :=
  1600^2 * Fintype.card K / (Fintype.card R:ℝ)^2

theorem capLevel_eq (K R : Type) [Fintype K] [Fintype R] [Nonempty K] [Nonempty R] :
    cutoff K R ^2 * (4/Fintype.card (K × R)) = capLevel K R := by
  rw [cutoff,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    Fintype.card_prod,Nat.cast_mul,capLevel]
  have hk : 0 < (Fintype.card K:ℝ) := by positivity
  have hr : 0 < (Fintype.card R:ℝ) := by positivity
  field_simp
  ring

private theorem fixed_cont {A B X : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] {f : A → B → ℝ} (hf : Continuous (Function.uncurry f))
    {g : X → B} (hg : Continuous g) (a : A) : Continuous (fun x => f a (g x)) :=
  hf.comp ((continuous_const (y := a)).prodMk hg)

omit [Nonempty R] in
theorem cap_right (W : StiefelArray K R) :
    Continuous (fun V => cap W (cols ι V)) :=
  fixed_cont (cap_continuous (K := K) (R := R)) (continuous_cols ι) W

theorem cap_tail (hr : 1000 ≤ Fintype.card R) (hk : Fintype.card R ≤ Fintype.card K)
    {W : StiefelArray K R} (hw : Controlled W (1600/Fintype.card R)) :
    unitaryHaarMeasure.real {V : Frame (K × R) | capLevel K R < cap W (cols ι V)} ≤
      3 * Real.exp (-(Fintype.card K:ℝ)) := by
  refine le_trans (transfer ι _ (measurableSet_lt measurable_const (cap_right ι W).measurable)
    {x | cutoff K R < ‖testMap W (array x)‖} ?_) ?_
  · intro V x hx L he hl
    change ¬ cutoff K R < ‖testMap W (array x)‖ at hx
    change ¬ capLevel K R < cap W (cols ι V)
    refine not_lt.mpr ?_
    rw [he,← capLevel_eq]
    exact (cap_transfer L).trans (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg (testMap W (array x))) (le_of_not_gt hx) 2) hl (sq_nonneg _) (sq_nonneg _))
  rw [Fintype.card_prod]
  exact (add_le_add (test_tail_fixed hw hk) (rate_radius hr)).trans_eq (by ring)

theorem cap_given (hr : 1000 ≤ Fintype.card R) (hk : Fintype.card R ≤ Fintype.card K)
    {W : StiefelArray K R} (h : Wᴴ * W = 1) (hw : Controlled W (1600/Fintype.card R)) :
    (∫ V, cap W (cols ι V) ∂unitaryHaarMeasure) ≤ capLevel K R +
      3 * Real.exp (-(Fintype.card K:ℝ)) * Fintype.card K := by
  have ht := cap_tail ι hr hk hw
  have hi := (cap_right ι W).integrable_of_hasCompactSupport
    (μ := unitaryHaarMeasure) (HasCompactSupport.of_compactSpace _)
  refine (exceptional hi (measurableSet_lt (measurable_const (a := capLevel K R))
    (cap_right ι W).measurable) (b := capLevel K R) (by unfold capLevel; positivity)
    (fun _ hv => le_of_not_gt hv) (fun V => product_cap_iso h (cols_iso ι V))).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (by positivity))

end QuantumSwitch.Gaussian
