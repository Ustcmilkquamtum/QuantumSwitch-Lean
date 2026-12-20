import Accuracy.Lower.FlagWindow.Physical
import Accuracy.Lower.FlagWindow.Tests

/-!
# One-sided environment bounds summed over the complete flag record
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

open Young.Orbit

variable {n k : ℕ} {T X Y : Register} {R E Z D : Type}
    [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype E] [DecidableEq E] [Nonempty E] [Fintype Z] [Fintype D] [DecidableEq D]
    (c : Comb T X Y n) (ι : R ↪ E) (active : Finset (Fin n)) (clean : D) (flag : E → D)
    (v : Space c E Z → ℂ)

theorem sum_cut {a : ℝ} {M : CMatrix (Words k R)} {g : ℝ}
    (hf : ∀ i, flag (ι i) = clean) (h : Tests a Finset.univ M)
    (Q : ∀ s, CMatrix (Words s R)) (hq : ∀ s, IsTest (Q s))
    (hc : ∀ s σ, Commute (Q s) (wires R s σ))
    (hr : ∀ s, LinearMap.range (Q s).toLin' ≤ symmetrySpan (wires R s) a k)
    (hg : 0 ≤ g) (hw : ∀ f : Fin k ↪o Fin n, (∀ i, f i ∈ active) →
      weight (lift c ι f M v) ≤ g) :
    ∑ ω, weight (lift c ι (list active clean ω)
      (Q (positions active clean ω).card) (mask c flag ω v)) ≤ n.choose k * g := by
  refine le_trans (Finset.sum_le_sum fun ω _ => sublist (list active clean ω) c ι
    (mask c flag ω v) active (fun i => (list_mem _ _ _ i).1) h (hq _) (hc _) (hr _)) ?_
  rw [Finset.sum_comm]
  simp only [sum_lift c flag ι _ hf]
  have hl : (allowed active k).card ≤ n.choose k := by
    have hcard := Finset.card_le_univ (allowed active k)
    simpa [Subsets,Finset.card_powersetCard] using hcard
  refine le_trans (Finset.sum_le_sum (g := fun _ => g) fun S hS =>
    hw _ (fun i => (Finset.mem_filter.mp hS).2 (enumerate_mem S i))) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hg

variable [DecidableEq Z] {b : Base T E n} {A : R → CMatrix T} {C : ℝ}

theorem sum_row (hf : ∀ i, flag (ι i) = clean)
    (he : ∀ i ∈ active, ∀ j, b.family i (ι j) = A j)
    (hv : v ∈ sector c Z (b.before 0)) (hc : RowBound A C) (hC : 0 ≤ C) (k : ℕ) :
    ∑ ω, weight (lift c ι (list active clean ω)
      (1 - rowCut R (positions active clean ω).card k) (mask c flag ω v)) ≤
      (n.choose (k+1) : ℝ) * (Fintype.card R + (k+1) - 1).choose (k+1) *
      (C / (Fintype.card R : ℝ))^(k+1) * weight v := by
  simp only [mul_assoc]
  have hv' := weight_nonneg v
  exact sum_cut c ι active clean flag v hf (sym_test _ _)
    (fun s => 1-rowCut R s k) (fun _ => complement_test rows_test)
    (fun s g => complement_perm (rowCut_perm R s k g)) (fun s => outside_rows R s k)
    (by positivity) (fun f h => symmetric f (fun i => he _ (h i)) hv hc)

theorem sum_column (hf : ∀ i, flag (ι i) = clean)
    (he : ∀ i ∈ active, ∀ j, b.family i (ι j) = A j)
    (hv : v ∈ sector c Z (b.before 0)) (hc : ColumnBound A C) (hC : 0 ≤ C) (k : ℕ) :
    ∑ ω, weight (lift c ι (list active clean ω)
      (1 - colCut R (positions active clean ω).card k) (mask c flag ω v)) ≤
      n.choose (k+1) * (C^(k+1) / (k+1).factorial) * weight v := by
  rw [mul_assoc]
  have hv' := weight_nonneg v
  exact sum_cut c ι active clean flag v hf (anti_test _ _)
    (fun s => 1-colCut R s k) (fun _ => complement_test cols_test)
    (fun _ g => complement_perm (columns_perm g)) (fun s => outside_cols R s k)
    (by positivity) (fun f h => wedge f (fun i => he _ (h i)) hv hc)

end

end QuantumSwitch.Accuracy.Lower.FlagWindow
