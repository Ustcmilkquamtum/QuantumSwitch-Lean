import Accuracy.Lower.Rare.Experiment

/-!
# Loss estimates on the actual clean and replacement lists

The environmental windows are applied on the whole trajectory before
conditioning on visible output. The same estimates therefore control
each selected output and any contractive readout of it.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Young
open QuantumSwitch.Paper.Lower.Environment
open QuantumSwitch.Accuracy.Lower.FlagWindow (mask positions list repack replaceIndex)

variable {k r n m j : ℕ} [NeZero k]

def cleanLoss (C : Protocol k n) (N : Noise k r) (D : Positions n)
    (v : State C) (j : ℕ) (ω : Pattern n) : ℝ :=
  let u := mask C Prod.fst ω v
  weight (u - lift C N.embedding (list D clean ω)
    (window (Fin r) (positions D clean ω).card j) u)

def yLoss (C : Protocol k n) (D : Positions n) (v : State C) (j : ℕ) (ω : Pattern n) : ℝ :=
  let u := mask C Prod.fst ω (repack C v)
  weight (u - lift C (replaceIndex replace (Fin k)) (list D replace ω)
    (rowCut (Fin k) (positions D replace ω).card j) u)

namespace Experiment

variable (G : Experiment k r n)

theorem clean_exact (l : Bit) :
    FlagWindow.Exact (sites G.D l) clean G.N.embedding Prod.fst G.run := by
  intro i hi e he hne
  rw [G.family hi] at hne
  exact G.N.clean_only G.P l (G.data l) (G.data_iso l) e he hne

theorem clean_eq (l : Bit) : ∀ i ∈ sites G.D l, ∀ x,
    G.run.family i (G.N.embedding x) = G.N.cleanGate G.P l (G.data l) x := by
  intro i hi x
  rw [G.family hi]
  exact G.N.clean_record G.P l (G.data l) (G.data_iso l) _

theorem fresh_y (i : Fin n) :
    FlagWindow.YBound (T := Wire k) replace (G.run.family i) G.P.p := by
  let l := side G.D i
  rw [G.family (l := l) (mem_sites.mpr rfl)]
  exact G.N.replacement G.P l (G.data l) (G.data_iso l)

theorem clean_loss [NeZero r] (C : Protocol k n) (l b : Bit)
    {a : ℝ} (hr : RowBound (T := .dim k) (Haar.opBlock (G.data l)) a)
    (hc : ColumnBound (T := .dim k) (Haar.opBlock (G.data l)) a)
    (ha : 0 ≤ a) (hs : G.P.p*n ≤ m) (hw : Wide a m r (j+1)) :
    ∑ ω, cleanLoss C G.N (sites G.D l) (G.state C b) j ω ≤ (1/2 : ℝ)^j := by
  have ht : G.P.p * a * n ≤ a * m := by
    rw [mul_comm G.P.p,mul_assoc]
    exact mul_le_mul_of_nonneg_left hs ha
  have hh := FlagWindow.total_loss G.N.embedding (sites G.D l) clean Prod.fst
    (fun _ => rfl) (G.clean_exact l) (G.clean_eq l) (G.state_mem C b)
    (G.N.clean_row G.P l (G.data l) hr) (G.N.clean_column G.P l (G.data l) hc) ha ht
    (k := j) (by simpa only [Fintype.card_fin] using hw)
  rw [G.state_weight,mul_one] at hh
  exact hh

theorem y_loss (C : Protocol k n) (D : Positions n) (b : Bit)
    (hs : G.P.p*n ≤ m) (hw : Wide 1 m k (j+1)) :
    ∑ ω, yLoss C D (G.state C b) j ω ≤ (1/2 : ℝ)^(j+1) := by
  have hh := FlagWindow.y_loss D replace (fun i _ => G.fresh_y i) (G.state_mem C b)
    G.P.nonneg (show (0:ℝ) ≤ 1 by norm_num) (s := m) (by simpa only [one_mul] using hs)
    (k := j) (by simpa only [Fintype.card_fin] using hw)
  rw [G.state_weight,mul_one] at hh
  exact hh

end Experiment
end QuantumSwitch.Accuracy.Lower.Rare
