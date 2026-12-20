import Accuracy.Lower.Past.Readout
import Accuracy.Lower.Past.Trace

/-!
# Vanishing of the replacement-centered prefix contribution
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

variable {k r n : ℕ} [NeZero k]

theorem centered (G : Experiment k r n) (C : Protocol k n) (s : Fin n)
    (ω : I s → Flag) (hω : ω (endAt s) = replace)
    (b : Bit) (S : Mask) (Q : CMatrix (Head k s))
    (hQ : ∀ x y, ∑ j, Q (setY x j) (setY y j) = 0) :
    (∑ d : Address, ∑ t : Tail C s,
      overlap (slice C s ω t (piece (G.actual C) b S d))
        (Q *ᵥ slice C s ω t (piece (G.actual C) b S d))) = 0 := by
  have ht := trace_zero (prefixCol C b S ω G) (prefixCol_pair C b S ω G hω) Q hQ
  rw [Fintype.sum_prod_type] at ht
  exact ht

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
