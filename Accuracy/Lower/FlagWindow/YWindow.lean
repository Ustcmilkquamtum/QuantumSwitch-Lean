import Accuracy.Lower.FlagWindow.Sequence

/-!
# Row cutoff for all actual replacements with stored inputs untouched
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

open Yoshida hiding weight

variable {n k s : ℕ} {T X Y : Register} {K D Z : Type}
  [DecidableEq D] [DecidableEq K] [DecidableEq Z] [Fintype K] [Fintype D] [Fintype Z]
  [Nonempty K] [Nonempty D] {c : Comb T X Y n}
  {v : Space c (D × K × K) Z → ℂ} {b : Base T (D × K × K) n}
  {a C : ℝ} (active : Finset (Fin n)) (r : D)

omit [Nonempty K] [Nonempty D] in
theorem yPower (e : Fin k ↪o Fin n)
    (he : ∀ i, YBound (T := T) r (b.family (e i)) a)
    (hv : v ∈ sector c Z (b.before 0)) (ha : 0 ≤ a)
    (j : K) (U : Matrix.unitaryGroup K ℂ) :
    ‖evaluate c (replaceIndex r K) e (repack c v) (orbit (seed j k) U)‖ ≤
      (a / (Fintype.card K : ℝ)) ^ k * weight v := by
  rw [evaluate_apply,row_orbit,contract_overlap c _ e (r,j),Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _),contract_repack,auxiliary_weight]
  exact probes_le r j _ c e he (direction_weight j U).le ha hv

theorem sum_y (he : ∀ i ∈ active, YBound (T := T) r (b.family i) a)
    (hv : v ∈ sector c Z (b.before 0)) (ha : 0 ≤ a) (k : ℕ) :
    ∑ ω, weight (lift c (replaceIndex r K) (list active r ω)
      (1 - rowCut K (positions active r ω).card k) (mask c Prod.fst ω (repack c v))) ≤
      (n.choose (k+1) : ℝ) * (Fintype.card K + (k+1) - 1).choose (k+1) *
      (a / (Fintype.card K : ℝ))^(k+1) * weight v := by
  simp only [mul_assoc]
  have hv' := weight_nonneg v
  exact sum_cut c (replaceIndex r K) active r Prod.fst (repack c v) (fun _ => rfl)
    (sym_test _ _) (fun s => 1-rowCut K s k) (fun _ => complement_test rows_test)
    (fun s g => complement_perm (rowCut_perm K s k g)) (fun s => outside_rows K s k)
    (by positivity) (fun f h => symmetric_of_power f _ (yPower r f (fun i => he _ (h i)) hv ha))

omit [Nonempty K] [Nonempty D] [DecidableEq Z] [Fintype Z] in
theorem mask_y (ω : Fin n → D) (z : Space c (D × K) Z → ℂ) :
    lift c (replaceIndex r K) (list active r ω) 1 (mask c Prod.fst ω z) =
      mask c Prod.fst ω z := by
  refine lift_one _ _ _ _ ?_
  intro x hx
  have hh := (mask_nonzero c Prod.fst ω hx).1
  refine ⟨fun i => (x.2.1 (list active r ω i)).2,?_⟩
  funext i
  exact Prod.ext ((congrFun hh _).trans (list_mem active r ω i).2) rfl

/-- All replacement records are tested, including those after the opening.
The row projector acts only on the Y registers. -/
theorem y_loss (he : ∀ i ∈ active, YBound (T := T) r (b.family i) a)
    (hv : v ∈ sector c Z (b.before 0)) (ha : 0 ≤ a)
    (hC : 0 ≤ C) (hs : a * n ≤ C * s) (hw : Wide C s (Fintype.card K) (k+1)) :
    ∑ ω, weight (mask c Prod.fst ω (repack c v) -
      lift c (replaceIndex r K) (list active r ω) (rowCut K (positions active r ω).card k)
        (mask c Prod.fst ω (repack c v))) ≤ (1/2 : ℝ)^(k+1) * weight v := by
  have h := (sum_y active r he hv ha k).trans (mul_le_mul_of_nonneg_right
    (row_rate_weighted hC ha hs Fintype.card_pos (Nat.succ_pos _) hw) (weight_nonneg _))
  simpa only [lift_sub,mask_y] using h

end

end QuantumSwitch.Accuracy.Lower.FlagWindow
