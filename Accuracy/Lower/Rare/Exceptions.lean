import Accuracy.Lower.Rare.Averages
import Paper.Lower.Estimate.Tails
import Paper.Lower.Environment.Random

/-!
# Haar exceptional sets and the four environmental losses

All activation patterns use the same pair of clean isometries. The
exceptional event may therefore be paid once for the whole sum.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT MeasureTheory
open QuantumSwitch.Paper.Lower.Estimate (bad penalty penalty_bad penalty_le
  penalty_integrable mean_penalty)
open QuantumSwitch.Paper.Lower.Environment (Wide haar_bad haar_measurable)

variable {k n r m j : ℕ} [NeZero k] [NeZero r] (C : Protocol k n)
    (D : Positions n) (P : Probability) (N : Noise k r) (ι : ColumnMap k r)

def allowance (ι : ColumnMap k r) (a : ℝ) (j : ℕ) (X : Sample k r) :=
  4 * penalty (bad (T := .dim k) ι a) j X

theorem allowance_integrable (a : ℝ) (j : ℕ) :
    Integrable (allowance ι a j) (distribution k r) :=
  (penalty_integrable _ j (haar_measurable (T := .dim k) ι a)).const_mul _

theorem allowance_average {a : ℝ} (ha : 65536 ≤ a) (hr : 1000 ≤ r) (hk : r ≤ k) (j : ℕ) :
    (∫ X, allowance ι a j X ∂distribution k r) ≤
      4 * ((1/2 : ℝ)^j + 2 * (a * Real.exp (-(k:ℝ)))) := by
  have hb : unitaryHaarMeasure.real (bad (T := .dim k) ι a) ≤ a * Real.exp (-(k:ℝ)) := by
    simpa only [Register.dim,Register.of,Fintype.card_fin,bad] using
      haar_bad (T := .dim k) ι (by simpa using hr) (by simpa using hk) ha
  unfold allowance distribution
  rw [integral_const_mul,mean_penalty (E := dims k r) (bad (T := .dim k) ι a) j (haar_measurable (T := .dim k) ι a)]
  gcongr

theorem loss_allowance {a : ℝ} (ha : 0 ≤ a) (hs : P.p*n ≤ m) (hw : Wide a m r (j+1))
    (X : Sample k r) :
    ∑ ω, (sample D P N ι X).losses C j ω ≤ allowance ι a j X := by
  let G := sample D P N ι X
  let S := bad (T := .dim k) ι a
  have h (l b : Bit) :
      ∑ ω, cleanLoss C G.N (sites G.D l) (G.state C b) j ω ≤ penalty S j X := by
    by_cases he : X.1 ∈ S ∨ X.2 ∈ S
    · exact (G.loss_trivial C j _ b).trans (penalty_bad _ _ X he)
    simp only [S,bad,Set.mem_ofPred_eq,not_or,not_not] at he
    refine le_trans ?_ (penalty_le _ _ X)
    fin_cases l
    · exact G.clean_loss C 0 b he.1.1 he.1.2 ha hs hw
    · exact G.clean_loss C 1 b he.2.1 he.2.2 ha hs hw
  have hh (b : Bit) : ∑ ω, G.loss C j b ω ≤ 2 * penalty S j X := by
    rw [two_mul]
    simp only [Experiment.loss,Finset.sum_add_distrib]
    exact add_le_add (h 0 b) (h 1 b)
  change ∑ ω, G.losses C j ω ≤ 4 * penalty S j X
  simp only [Experiment.losses,Finset.sum_add_distrib]
  linarith only [hh 0,hh 1]

end QuantumSwitch.Accuracy.Lower.Rare
