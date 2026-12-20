import Accuracy.Lower.Past.Global

/-!
# The whole private measurement has one causal error term
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

variable {k n r m : ℕ} [NeZero k] (G : Experiment k r n)
  (C : Protocol k n) (A : Positions n) (b : Bit)

theorem centered_full (hm : m ≤ k^2) (S : Mask) :
    ∑ d, (centeredTest C A m hm).value (piece (G.actual C) b S d) = 0 := by
  simp only [centeredTest,Test.difference,charged,fresh,gather_weight,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun φ _ => observer_full A φ G C m b S

theorem total_charge {ε : ℝ} (h : Simulates C G.D ε)
    (hε : 0 ≤ ε) (he : ε ≤ G.P.p^4) (hm : m ≤ k^2) :
    weight (charged C A m (G.output C b)) ≤ 136 * Real.sqrt ε +
      ((m:ℝ)/(k:ℝ)^2) * weight (G.output C b) := by
  have he' : ε ≤ 1 := he.trans (pow_le_one₀ G.P.nonneg G.P.le_one)
  have hh := (abs_le.mp ((G.close h).causal b (centeredTest C A m hm)
    (centered_full G C A b hm) hε he')).2
  change weight (charged C A m (G.output C b)) - weight (fresh C A m (G.output C b)) ≤ _ at hh
  exact (sub_le_iff_le_add.mp hh).trans (add_le_add le_rfl (fresh_small _ _ _ _))

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
