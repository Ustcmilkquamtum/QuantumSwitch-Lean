import Accuracy.Lower.FlagWindow.Rates
import Accuracy.Lower.FlagWindow.Total

/-!
# Window loss for a complete instrument with adaptively selected clean records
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

variable {n s k : ℕ} {T X Y : Register} {R E Z D : Type}
    [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype E] [DecidableEq E] [Nonempty E] [Fintype Z] [DecidableEq Z]
    [Fintype D] [DecidableEq D]
    {c : Comb T X Y n} (ι : R ↪ E) (active : Finset (Fin n)) (clean : D) (flag : E → D)
    {v : Space c E Z → ℂ} {b : Base T E n} {A : R → CMatrix T} {C a : ℝ}

omit [Fintype D] [Nonempty R] in
theorem split (hv : v ∈ sector c Z (b.before 0)) (hx : Exact active clean ι flag b)
    (ω : Fin n → D) (k : ℕ) :
    let f := list active clean ω
    let z := mask c flag ω v
    let u := (positions active clean ω).card
    weight (z - lift c ι f (window R u k) z) ≤
      weight (lift c ι f (1-rowCut R u k) z) +
      weight (lift c ι f (1-colCut R u k) z) := by
  dsimp only
  rw [lift_sub,lift_sub,lift_one _ _ _ _ (support active clean ω ι flag hv hx),
    window,lift_mul]
  exact discard_two (lift_projector _ _ _ rows_test.adj rows_test.sq) _

/-- The test is conditional on the full private flag record. The estimate is
unconditional: each particular physical subset has been charged only once.
One may take a = p C for clean probability at most p and s ≥ p n. -/
theorem total_loss
    (hf : ∀ i, flag (ι i) = clean) (hx : Exact active clean ι flag b)
    (he : ∀ i ∈ active, ∀ j, b.family i (ι j) = A j)
    (hv : v ∈ sector c Z (b.before 0)) (hr : RowBound A a) (hc : ColumnBound A a)
    (hC : 0 ≤ C) (hs : a * n ≤ C * s) (hw : Wide C s (Fintype.card R) (k+1)) :
    ∑ ω, weight (mask c flag ω v - lift c ι (list active clean ω)
      (window R (positions active clean ω).card k) (mask c flag ω v)) ≤
      (1/2 : ℝ)^k * weight v := by
  have ha : 0 ≤ a := (sq_nonneg _).trans hc
  have h₁ := (sum_row c ι active clean flag v hf he hv hr ha k).trans
    (mul_le_mul_of_nonneg_right (row_rate_weighted hC ha hs Fintype.card_pos
      (Nat.succ_pos _) hw) (weight_nonneg _))
  have h₂ := (sum_column c ι active clean flag v hf he hv hc ha k).trans
    (mul_le_mul_of_nonneg_right (col_rate_weighted hC ha hs (Nat.succ_pos _) hw)
      (weight_nonneg _))
  refine le_trans (Finset.sum_le_sum fun ω _ => split ι active clean flag hv hx ω k) ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [pow_succ]; ring

end

end QuantumSwitch.Accuracy.Lower.FlagWindow
