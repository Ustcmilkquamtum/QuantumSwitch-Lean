import Paper.Lower.Environment.Column
import Paper.Lower.Environment.Row
import Paper.Lower.Environment.Support
import Paper.Lower.Environment.Rates

/-!
# Simultaneous row and column cutoff for untouched records
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open Young

variable {R E Z : Type} [Fintype R] [DecidableEq R] {s k : ℕ}

def window (R : Type) [Fintype R] [DecidableEq R] (s k : ℕ) : CMatrix (Words s R) :=
  rowCut R s k * colCut R s k

theorem window_test : IsTest (window R s k) := by
  have hr : IsTest (rowCut R s k) := rows_test
  have hc : IsTest (colCut R s k) := cols_test
  have hm : Commute (rowCut R s k) (colCut R s k) := rows_cols
  constructor
  · rw [window, Matrix.conjTranspose_mul, hr.adj, hc.adj, hm.eq]
  · rw [window, Matrix.mul_assoc, ← Matrix.mul_assoc (colCut R s k), ← hm.eq,
      Matrix.mul_assoc (rowCut R s k), hc.sq, ← Matrix.mul_assoc, hr.sq]

theorem window_perm (g : Equiv.Perm (Fin s)) :
    Commute (window R s k) (wires R s g) :=
  (rowCut_perm R s k g).mul_left (columns_perm g)

theorem discard_two [Fintype E] {P Q : Module.End ℂ (E → ℂ)}
    (h : Projector P) (v : E → ℂ) :
    weight (v - P (Q v)) ≤ weight (v - P v) + weight (v - Q v) := by
  have ho : overlap (v - P v) (P (v - Q v)) = 0 := by
    rw [h.adjoint, map_sub, h.square, sub_self, overlap_zero_left]
  have he : v - P (Q v) = v - P v + P (v - Q v) := by
    rw [map_sub]; abel
  rw [he, weight_add_orthogonal ho]
  exact add_le_add le_rfl (h.bound _)

variable [Fintype E] [DecidableEq E] [Nonempty E] [Fintype Z] [DecidableEq Z]
  {T X Y : Register} {n : ℕ} {c : Comb T X Y n} {e : Fin s ↪o Fin n}
  {ι : R ↪ E} {v : Space c E Z → ℂ}

omit [DecidableEq Z] in
theorem window_lift : Projector (lift c ι e (window R s k) : Module.End ℂ (Space c E Z → ℂ)) :=
  lift_projector c ι e window_test.adj window_test.sq

omit [DecidableEq Z] in
theorem trivial_loss (k : ℕ) (v : Space c E Z → ℂ) (ι : R ↪ E) (e : Fin s ↪o Fin n) :
    weight (v - lift c ι e (window R s k) v) ≤ weight v := by
  exact (le_add_of_nonneg_left (weight_nonneg _)).trans_eq (window_lift.losses v)

variable [Nonempty R] {b : Base T E n} {A : R → CMatrix T} {C : ℝ}

theorem one_sided (e : Fin s ↪o Fin n) (he : ∀ i, b.family (e i) = embed ι A)
    (hv : v ∈ sector c Z (b.before 0)) (h₁ : RowBound A C) (h₂ : ColumnBound A C)
    (hw : Wide C s (Fintype.card R) (k+1)) :
    weight (lift c ι e (1-rowCut R s k) v) ≤ (1/2 : ℝ)^(k+1) * weight v ∧
    weight (lift c ι e (1-colCut R s k) v) ≤ (1/2 : ℝ)^(k+1) * weight v := by
  have hC : 0 ≤ C := (sq_nonneg _).trans h₂
  exact ⟨(row_tail e he hv h₁ k).trans (mul_le_mul_of_nonneg_right
    (row_rate hC Fintype.card_pos (Nat.succ_pos _) hw) (weight_nonneg _)),
    (column_tail e he hv h₂ k).trans (mul_le_mul_of_nonneg_right
    (col_rate hC (Nat.succ_pos _) hw) (weight_nonneg _))⟩

/-- Deterministic part of S3.8. Both local operator bounds are hypotheses
on the same channel, independent of the choice of circuit. -/
theorem window_loss (e : Fin s ↪o Fin n) (he : ∀ i, b.family (e i) = embed ι A)
    (hv : v ∈ sector c Z (b.before 0)) (h₁ : RowBound A C) (h₂ : ColumnBound A C)
    (hw : Wide C s (Fintype.card R) (k+1)) :
    weight (v - lift c ι e (window R s k) v) ≤ (1/2 : ℝ)^k * weight v := by
  obtain ⟨hr,hc⟩ := one_sided e he hv h₁ h₂ hw
  rw [lift_sub, supported_one he hv] at hr hc
  rw [window, lift_mul]
  refine (discard_two (lift_projector c ι e rows_test.adj rows_test.sq) v).trans
    ((add_le_add hr hc).trans_eq ?_)
  rw [pow_succ]
  ring

end

end QuantumSwitch.Paper.Lower.Environment
