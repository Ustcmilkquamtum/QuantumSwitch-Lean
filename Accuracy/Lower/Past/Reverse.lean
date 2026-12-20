import Accuracy.Lower.Past.RepeatCost

/-!
# Rare activation reverse-order Bell bound with a single causal error

On retained histories the earlier replacement list always has at most
m entries. In the auxiliary test on unrestricted histories, charge a first
hit only when the earlier opposite list still has at most m entries. This
decision uses the prefix only. No cutoff of the first-hit list is needed
because the sum of its squared amplitudes is at most the original mass.
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower
open QuantumSwitch.Paper.Lower.Reverse (Wave)
open QuantumSwitch.Accuracy.Lower.FlagWindow (positions)

variable {k n r m : ℕ} [NeZero k] (G : Experiment k r n) (C : Protocol k n)
  (b : Bit) {ε : ℝ}

private theorem reverse_algebra {X I J E M V P U : ℝ}
    (hi : I ≤ 4 * (136*E + M*V))
    (hj : J ≤ 264196*M*V + 1030*U)
    (hv : V ≤ 2*P) (hx : X ≤ 2*(I+J))
    (he : 0 ≤ E) (hm : 0 ≤ M) (hp : 0 ≤ P) (hu : 0 ≤ U) :
    X ≤ 10000000 * (M*P + E + U) := by
  linarith only [hi,hj,hx,he,hu,mul_le_mul_of_nonneg_left hv hm,mul_nonneg hm hp]

omit [NeZero k] in
theorem reverse_sum (A : Positions n) (v : Rare.Vector C) :
    (∑ ω : Pattern n, if count ω ≤ m then
      tests (positions A replace ω) (positions Aᶜ replace ω) (wave C ω v) else 0) ≤
    2 * ((∑ ω : Pattern n, if count ω ≤ m then
      firstTerm (positions A replace ω) (positions Aᶜ replace ω) (wave C ω v) else 0) +
      ∑ ω : Pattern n, if count ω ≤ m then
      repeatTerm (positions A replace ω) (positions Aᶜ replace ω) (wave C ω v) else 0) := by
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : count ω ≤ m
  · simp only [ite_eq_left h]
    exact split_tests _ _ _ (marked_disjoint A ω)
  · simp [h]

theorem reverse (h : Simulates C G.D ε) (hε : 0 ≤ ε) (he : ε ≤ G.P.p^4)
    (hs : G.P.p*n ≤ m) (hm : m ≤ k^2) :
    (∑ ω : Pattern n, if count ω ≤ m then
      ∑ s ∈ positions (sites G.D b) replace ω, ∑ t ∈ positions (sites G.D b)ᶜ replace ω,
      if t < s then weight (Reverse.R t (Reverse.Q s t (Reverse.P s
        (wave C ω (G.output C b))))) else 0 else 0) ≤
    10000000 * ((m:ℝ)/(k:ℝ)^2 * G.P.p^2 + Real.sqrt ε + (n:ℝ)^2 * (1/2:ℝ)^k) := by
  have hi := first_all (sites G.D b) G C b h hε he hm
  have hj := repeat_all (sites G.D b) G C b hs hm
  rw [mul_assoc 1030] at hj
  have hv := G.output_le h he b
  have hx := reverse_sum (m := m) C (sites G.D b) (G.output C b)
  exact reverse_algebra hi hj hv hx
    (Real.sqrt_nonneg _) (by positivity) (sq_nonneg _) (by positivity)

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
