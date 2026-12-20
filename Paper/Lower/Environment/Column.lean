import Paper.Lower.Environment.WedgeTest
import Paper.Lower.Environment.Cutoff

/-!
# Column tail of a fixed-channel adaptive circuit
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open Young
open scoped Kronecker Matrix.Norms.L2Operator

variable {T X Y : Register} {R E Z : Type} [Fintype R] [DecidableEq R]
  {A : R → CMatrix T} {C : ℝ}

def ColumnBound (A : R → CMatrix T) (C : ℝ) : Prop :=
  ‖∑ i, creation R i ⊗ₖ A i‖ ^ 2 ≤ C

theorem creation_bound (h : ColumnBound A C) (m : ℕ) :
    Bound (((m+1 : ℕ) : ℝ)⁻¹ * C) (∑ i, wedgeStep m i ⊗ₖ A i) := by
  have hh : Bound C (∑ i, creation R i ⊗ₖ A i) := (Bound.of_norm _).mono h
  simp only [wedgeStep, Matrix.smul_kronecker, ← Finset.smul_sum]
  rw [← root_norm m]
  exact hh.scalar _

theorem factorial_product (C : ℝ) (k : ℕ) :
    ∏ j ∈ Finset.range k, (((j+1 : ℕ) : ℝ)⁻¹ * C) = C^k / (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring

variable [Fintype E] [DecidableEq E] [Nonempty E] [Fintype Z] [DecidableEq Z]
  {n k s : ℕ} {c : Comb T X Y n} {v : Space c E Z → ℂ} {b : Base T E n}
  {ι : R ↪ E}

theorem alternating_bound (e : Fin k ↪o Fin n)
    (he : ∀ i, b.family (e i) = embed ι A)
    (hv : v ∈ sector c Z (b.before 0)) (hc : ColumnBound A C) :
    weight (lift c ι e (antiTest R k) v) ≤ (C^k / k.factorial) * weight v := by
  obtain ⟨d⟩ := ‹Nonempty E›
  have hC : 0 ≤ C := (sq_nonneg _).trans hc
  have hs := sequential_bound (vacuum R) wedgeStep ι d e he hv (vacuum_weight _)
    (a := fun m => ((m+1 : ℕ) : ℝ)⁻¹ * C) (fun _ => by positivity) (creation_bound hc)
  rw [factorial_product] at hs
  rw [← lift_expectation c ι e v (anti_test R k).toIsTest, antiTest,
    contract_overlap c ι e d, Complex.ofReal_re]
  exact hs

theorem column_tail [Nonempty R] (e : Fin s ↪o Fin n)
    (he : ∀ i, b.family (e i) = embed ι A)
    (hv : v ∈ sector c Z (b.before 0)) (hc : ColumnBound A C) (k : ℕ) :
    weight (lift c ι e (1 - colCut R s k) v) ≤
      s.choose (k+1) * (C^(k+1) / (k+1).factorial) * weight v := by
  rw [mul_assoc]
  exact col_bound c ι e v (anti_test _ _) fun f =>
    alternating_bound (f.trans e) (fun i => he (f i)) hv hc

end

end QuantumSwitch.Paper.Lower.Environment
