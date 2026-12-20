import Accuracy.Lower.FlagWindow.Selected

/-!
# Symmetric and alternating tests on specified clean times
-/

namespace QuantumSwitch.Accuracy.Lower.FlagWindow

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open QuantumSwitch.Young
open scoped Kronecker Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

open MeasureTheory
open Yoshida hiding weight

variable {T X Y : Register} {R E Z : Type} [Fintype R] [DecidableEq R]
  {A : R → CMatrix T} {C : ℝ} {k n : ℕ}
  [Fintype E] [DecidableEq E] [Nonempty E] [Fintype Z] [DecidableEq Z]
  {c : Comb T X Y n} {v : Space c E Z → ℂ} {b : Base T E n}
  {ι : R ↪ E}

theorem wedge (e : Fin k ↪o Fin n) (he : ∀ i j, b.family (e i) (ι j) = A j)
    (hv : v ∈ sector c Z (b.before 0)) (hc : ColumnBound A C) :
    weight (lift c ι e (antiTest R k) v) ≤ (C^k / k.factorial) * weight v := by
  obtain ⟨d⟩ := ‹Nonempty E›
  have hC : 0 ≤ C := (sq_nonneg _).trans hc
  have hs := on_positions ι d (vacuum R) wedgeStep e he hv (vacuum_weight _)
    (a := fun m => ((m+1 : ℕ) : ℝ)⁻¹ * C) (fun _ => by positivity) (creation_bound hc)
  rw [factorial_product] at hs
  rw [← lift_expectation c ι e v (anti_test R k).toIsTest,antiTest,
    contract_overlap c ι e d, Complex.ofReal_re]
  exact hs

theorem power (e : Fin k ↪o Fin n) (he : ∀ i j, b.family (e i) (ι j) = A j)
    (hv : v ∈ sector c Z (b.before 0)) (hc : RowBound A C)
    (r : R) (U : Matrix.unitaryGroup R ℂ) :
    ‖evaluate c ι e v (orbit (seed r k) U)‖ ≤
      (C / (Fintype.card R : ℝ)) ^ k * weight v := by
  obtain ⟨d⟩ := ‹Nonempty E›
  have hu := (direction_weight r U).le
  have hp : 0 ≤ C / (Fintype.card R : ℝ) := (sq_nonneg _).trans (hc _ hu)
  rw [evaluate_apply,row_orbit,contract_overlap c ι e d,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _)]
  have hs := on_positions ι d (fun _ : Unit => 1) (rowStep (direction r U)) e he hv
    (by simp [weight]) (a := fun _ => C / (Fintype.card R : ℝ)) (fun _ => hp)
    (row_bound_step hc hu)
  simpa only [rowTest,Finset.prod_const,Finset.card_range] using hs

omit [DecidableEq Z] in
theorem symmetric_of_power [Nonempty R] (e : Fin k ↪o Fin n)
    (g : ℝ) (hf : ∀ (r : R) (U : Matrix.unitaryGroup R ℂ),
      ‖evaluate c ι e v (orbit (seed r k) U)‖ ≤ g) :
    weight (lift c ι e (symTest R k) v) ≤ (Fintype.card R + k - 1).choose k * g := by
  let r : R := Classical.arbitrary _
  let L := (evaluate c ι e v).toContinuousLinearMap
  have hh : ‖L (mean (seed r k))‖ ≤ g := by
    rw [mean, ← L.integral_comp_comm (orbit_integrable _)]
    have hi := norm_integral_le_of_norm_le_const
      (μ := unitaryHaarMeasure) (f := fun U => L (orbit (seed r k) U))
      (Filter.Eventually.of_forall (hf r))
    simpa using hi
  rw [← lift_expectation c ι e v (sym_test R k).toIsTest, ← evaluate_apply, sym_mean r, map_smul]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_smul, Complex.norm_natCast]
  exact mul_le_mul (by exact_mod_cast sym_rank R k) hh (norm_nonneg _) (by positivity)

theorem symmetric [Nonempty R] (e : Fin k ↪o Fin n)
    (he : ∀ i j, b.family (e i) (ι j) = A j)
    (hv : v ∈ sector c Z (b.before 0)) (hc : RowBound A C) :
    weight (lift c ι e (symTest R k) v) ≤
      (Fintype.card R + k - 1).choose k * ((C / (Fintype.card R : ℝ))^k * weight v) :=
  symmetric_of_power e _ (power e he hv hc)

end

end QuantumSwitch.Accuracy.Lower.FlagWindow
