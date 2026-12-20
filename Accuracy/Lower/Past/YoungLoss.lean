import Accuracy.Lower.Past.Port

/-!
# Exponential row tail unrestricted by the future flags
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower.Environment (Wide)
open QuantumSwitch.Accuracy.Lower.FlagWindow (positions)

variable {k r n m : ℕ} [NeZero k]

theorem enough (hm : m ≤ k^2) : Wide 1 m k (256*k + 1) := by
  have hk' : 0 < k := NeZero.pos k
  have hk : 0 < (k:ℝ) := by positivity
  have hh : (m:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hm
  have h₁ := Real.sqrt_le_iff.mpr ⟨hk.le,hh⟩
  have h₂ : (m:ℝ)/k ≤ k := (div_le_iff₀ hk).mpr (by simpa only [sq] using hh)
  unfold Wide
  push_cast
  linarith only [h₁,h₂]

theorem spill_selected (G : Experiment k r n) (C : Protocol k n)
    (D : Positions n) (b : Bit) (ω : Pattern n) :
    weight (spill (positions D replace ω) (wave C ω (G.output C b))) ≤
      yLoss C D (G.state C b) (256*k) ω := by
  have he : G.output C b = read C (b,both,both) (G.state C b) :=
    (read_trajectory C G.run.family b both (b,both,both)).symm
  rw [he]
  exact spill_le _ _ _ _ _

theorem spill_total (G : Experiment k r n) (C : Protocol k n)
    (D : Positions n) (b : Bit) (hs : G.P.p*n ≤ m) (hm : m ≤ k^2) :
    ∑ ω, weight (spill (positions D replace ω) (wave C ω (G.output C b))) ≤
      (1/2 : ℝ)^k := by
  exact (Finset.sum_le_sum (fun ω _ => spill_selected G C D b ω)).trans
    ((G.y_loss C D b hs (enough hm)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
