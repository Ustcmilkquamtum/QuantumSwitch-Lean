import Accuracy.Optimal.Precision.UniformRows
import Accuracy.Optimal.Precision.SignedResult
import Accuracy.Optimal.Precision.HeadResult
import Accuracy.Optimal.Precision.LinkResult
import Accuracy.Optimal.Precision.Program.Result
import Accuracy.Optimal.Precision.FrontAResult
import Accuracy.Optimal.Precision.BlockBell
import Accuracy.Optimal.Shared.GoodTail
import Accuracy.Optimal.Shared.BLocalPrice
import Accuracy.Optimal.Shared.CoincidentPrice
import Accuracy.Optimal.Shared.PairPrice
import Accuracy.Optimal.Shared.BackA
import Accuracy.Optimal.Shared.InsertionPrice

/-! # Choosing absolute constants before the circuit, dimension and accuracy -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000


open Shared

/-- All three tested sectors and the comparison in both orders use one
and the same capture. In particular a direction selected by the readout
can depend on its outcome. The cost is uniform over this selection. -/
theorem uniform_costs {K : ℕ} [NeZero K] {c B : ℝ} (hc : 0 < c)
    (hc' : c ≤ 1/2) (hB : 1 ≤ B) (h : PhysicalCosts K B) :
    UniformCosts K c B := by
  obtain ⟨H,hH,iH,sectors⟩ := sectors_of_tail Shared.good_tail K hc
  obtain ⟨D,hD,localB⟩ := Shared.b_local_price
  obtain ⟨R,hR,coincide⟩ := Shared.coincident_price
  obtain ⟨J,hJ,pairs⟩ := Shared.pair_price
  obtain ⟨W,hW,iW,signed⟩ := signed_rows (K := K) hc hc' hB
  obtain ⟨U,hU,iU,directed⟩ := uniform_rows K hc B
  obtain ⟨G,hG,iG,program⟩ := program_price (K := K) hc hc' hB
    (2*(H+1)) (by linarith only [hH])
  obtain ⟨E,hE,iE,head⟩ := head_price (K := K) hB H hH
  obtain ⟨L,hL,iL,links⟩ := link_rows_price K hB
  obtain ⟨M,hM,iM,front⟩ := front_a_price K hB H hH
  obtain ⟨N,hN,iN,back⟩ := Shared.back_a_price K hB H hH
  obtain ⟨Y,hY,iY,insertions⟩ := Shared.insertion_price (K := K) hB H hH
  obtain ⟨i₀,large⟩ := large_setting K B
  obtain ⟨A,hA,finish⟩ := h H D R J W U G E L M N Y
    hH hD hR hJ hW hU hG hE hL hM hN hY
  refine ⟨A,hA,i₀+iH+iW+iU+iG+iE+iL+iM+iN+iY,?_⟩
  intro k q _ hk hl S hsc hsb hg C a
  obtain ⟨hs,hr⟩ := large (by omega) hl S hsb hg
  have hsec := sectors (by omega) hs.size S C a
  obtain ⟨P,Q,ga⟩ := hsec true 1 (Or.inl rfl)
  obtain ⟨V,T,gb⟩ := hsec false 1 (Or.inr rfl)
  obtain ⟨P₀,Q₀,gx⟩ := hsec true 0 (Or.inl rfl)
  refine ⟨S.paid C a 0 1,S.mask C a,(S.staged C a).marks_left _ _,?_⟩
  exact finish S hsb hs hr C a P Q V T ga gb
    (localB S C a) (coincide S C a) (pairs S C a)
    (signed (by omega) hl S hsc hsb hg C a)
    (directed (by omega) S hsb hs C a)
    (program (by omega) hl S hsc hsb hg C a (S.ordinary_bell C a hs.size hH ga))
    (head (by omega) hl S hsb C a P Q ga)
    (links (by omega) S hsb hs C a)
    (front (by omega) S hsb hs C a P Q V T ga gb)
    (back (by omega) S hsb hs C a V T gb)
    (insertions (by omega) hl S hsb hs C a P₀ Q₀ V T gx gb (S.block_bell C a))

end QuantumSwitch.Accuracy.Optimal.Precision
