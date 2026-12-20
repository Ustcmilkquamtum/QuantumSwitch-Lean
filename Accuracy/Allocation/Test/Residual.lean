import Accuracy.Allocation.Test.Reject
import Accuracy.Allocation.Test.HaarX

/-! # The data and flag residuals from the physical Haar test (alloc-G, alloc-x) -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

open MeasureTheory
variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

theorem variance_test [Nonempty I] (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (hε : 0 ≤ ε) (d : Color) :
    variance C Q p 0 d ≤ 32 * N * ε := by
  let o : I := Classical.arbitrary I
  let V := measured C Q d
  have ht := integral_mono (HaarX.rejected_integrable o V)
    (integrable_const (16 * (N:ℝ) * ε)) (rejected_bound hs hQ hpos C hA d o)
  rw [HaarX.second,integral_const,probReal_univ,one_smul,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at ht
  have hn : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  refine (variance_le C Q p d).trans ?_
  change HaarX.residual V ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card I:ℝ))
  linarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ (N:ℝ) * ε by positivity)]

theorem residual [Nonempty I] (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (hε : 0 ≤ ε)
    (hp : 0 ≤ p) (b₀ : Fin 2) (d : Color) :
    ∑ j, mass (inserted C Q b₀ d j - predicted C p b₀ d (a C Q d j) (b C Q d j)
      (g C Q d j)) ≤ 128 * N * ε :=
  residual_estimate hs hQ hpos C hA hp d (variance_test hs hQ hpos C hA hε d) b₀

end QuantumSwitch.Accuracy.Allocation.Test
