import Accuracy.Optimal.Moderate.Rectangle
import Accuracy.Optimal.Shared.RowLower
import Accuracy.Optimal.Moderate.SubsetMass

/-!
# From subset projections to the discarded first-row mass

The estimate holds for every explicitly embedded list, with arbitrary
unexamined registers.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open scoped MatrixOrder ComplexOrder

variable {T E A : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    [Fintype E] [DecidableEq E] [Nonempty E] [Fintype A] {m : ℕ}

theorem block_monotone (B : Paper.Lower.Reverse.Block A E)
    {P Q : CMatrix E} (hp : P ≤ Q) (w : A → ℂ) :
    (overlap w (B.act P w)).re ≤ (overlap w (B.act Q w)).re := by
  rw [← sub_nonneg] at hp
  have he (v : E → ℂ) : 0 ≤ (overlap v ((Q-P) *ᵥ v)).re :=
    (Complex.nonneg_iff.mp (hp.posSemidef.dotProduct_mulVec_nonneg v)).1
  rw [← sub_nonneg,← Complex.sub_re,← overlap_sub_right,← B.act_sub]
  obtain ⟨i⟩ := ‹Nonempty E›
  rw [overlap,B.spread i,Complex.re_sum]
  refine Finset.sum_nonneg fun z _ => ?_
  simp only [B.act_on]
  exact he (w ∘ B.put z)

theorem block_mass (B : Paper.Lower.Reverse.Block A (Words m T))
    (h : ℕ) (u : A → ℂ) :
    weight (u - B.act (rowCut T m h) u) ≤
      ∑ J ∈ Finset.univ.powersetCard (h+1), weight (B.act (subsetSym (wires T m) J) u) := by
  have hp : (1 - rowCut T m h) ≤ symTotal (wires T m) (h+1) := by
    simpa using symTotal_lower T m h (h+1)
  have he := block_monotone B hp u
  rw [B.act_sub,B.act_one,overlap_sub_right,overlap_self,Complex.sub_re,Complex.ofReal_re,
    (B.projector (rowCut_adjoint _ _ _) (rowCut_square _ _ _)).expectation,
    Complex.ofReal_re,symTotal,B.act_sum,overlap_sum_right,Complex.re_sum] at he
  have hf := (B.projector (rowCut_adjoint T m h) (rowCut_square T m h)).losses u
  rw [← hf,add_sub_cancel_left] at he
  refine he.trans_eq (Finset.sum_congr rfl fun J _ => ?_)
  rw [(B.projector (subsetSym_adjoint (wires_unitary _ _) _) (subsetSym_square _ _)).expectation,
    Complex.ofReal_re]


end QuantumSwitch.Accuracy.Optimal.Moderate
