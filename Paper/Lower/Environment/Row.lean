import Paper.Lower.Environment.Power
import Paper.Lower.Environment.Cutoff

/-!
# Row tail of a fixed-channel adaptive circuit
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open Young MeasureTheory
open Yoshida hiding weight
open scoped Matrix.Norms.L2Operator

variable {T X Y : Register} {R E Z : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {A : R → CMatrix T} {C : ℝ} {s k n : ℕ}
  [Fintype E] [DecidableEq E] [Nonempty E] [Fintype Z] [DecidableEq Z]
  {c : Comb T X Y n} {v : Space c E Z → ℂ} {b : Base T E n}
  {ι : R ↪ E}

theorem symmetric_bound (e : Fin k ↪o Fin n)
    (he : ∀ i, b.family (e i) = embed ι A)
    (hv : v ∈ sector c Z (b.before 0)) (hc : RowBound A C) :
    weight (lift c ι e (symTest R k) v) ≤
      (Fintype.card R + k - 1).choose k * ((C / (Fintype.card R : ℝ))^k * weight v) := by
  let r : R := Classical.arbitrary _
  let L := (evaluate c ι e v).toContinuousLinearMap
  have hh : ‖L (mean (seed r k))‖ ≤ (C / (Fintype.card R : ℝ))^k * weight v := by
    rw [mean, ← L.integral_comp_comm (orbit_integrable _)]
    have hi := norm_integral_le_of_norm_le_const
      (μ := unitaryHaarMeasure) (f := fun U => L (orbit (seed r k) U))
      (Filter.Eventually.of_forall (row_test_bound e he hv hc r))
    simpa using hi
  rw [← lift_expectation c ι e v (sym_test R k).toIsTest, ← evaluate_apply, sym_mean r, map_smul]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_smul, Complex.norm_natCast]
  exact mul_le_mul (by exact_mod_cast sym_rank R k) hh (norm_nonneg _) (by positivity)

theorem row_tail (e : Fin s ↪o Fin n)
    (he : ∀ i, b.family (e i) = embed ι A)
    (hv : v ∈ sector c Z (b.before 0)) (hc : RowBound A C) (k : ℕ) :
    weight (lift c ι e (1 - rowCut R s k) v) ≤
      (s.choose (k+1) : ℝ) * (Fintype.card R + (k+1) - 1).choose (k+1) *
      (C / (Fintype.card R : ℝ))^(k+1) * weight v := by
  simp only [mul_assoc]
  exact row_bound c ι e v (sym_test _ _) fun f =>
    symmetric_bound (f.trans e) (fun i => he (f i)) hv hc

end

end QuantumSwitch.Paper.Lower.Environment
