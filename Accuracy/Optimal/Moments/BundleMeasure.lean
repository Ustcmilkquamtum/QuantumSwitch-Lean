import Accuracy.Optimal.Moments.ProjectCost
import Accuracy.Optimal.Moments.HighMass

/-! # Commuting the memory measurement through a fixed source column -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

namespace Chain.Choice

variable {P : Chain k q} (K : P.Choice) {H : Type} [Fintype H] [DecidableEq H]
  {F : Type} [Fintype F] [DecidableEq F]

def pick (z : K.outcomes) (ξ : P.Last × H → ℂ) : K.dest z × H → ℂ := spect H (K.K z) *ᵥ ξ

omit [NeZero k] in
theorem pick_weight (ξ : P.Last × H → ℂ) : ∑ z, weight (K.pick z ξ) ≤ weight ξ := by
  have he (z : K.outcomes) :
      weight (K.pick z ξ) = weight (((1 : CMatrix H) ⊗ₖ K.K z) *ᵥ (ξ ∘ Equiv.prodComm H P.Last)) := by
    apply relabel_weight (Equiv.prodComm H (K.dest z)) (Equiv.prodComm H P.Last)
    intro i j
    exact mul_comm _ _
  simp_rw [he]
  have ht := K.outside (ξ ∘ Equiv.prodComm H P.Last) 1 Matrix.PosSemidef.one
  simp only [Matrix.one_kronecker_one,energy_one] at ht
  exact ht.trans_eq (weight_reindex (Equiv.prodComm H P.Last) ξ)

omit [NeZero k] in
theorem pick_stow (z : K.outcomes) {I : Type} [Fintype I] [DecidableEq I]
    (ξ : P.Last × F × I → ℂ) (B : CMatrix I) :
    stow (K.dest z) F B *ᵥ K.pick z ξ = K.pick z (stow P.Last F B *ᵥ ξ) := by
  simp only [pick,stow,Matrix.mulVec_mulVec,spect_move (X := P.Last) (Y := K.dest z)]

omit [NeZero k] in
theorem pick_tail (ξ : P.Last × F × Tape k q → ℂ) (R : CMatrix (Tape k q)) :
    ∑ z, weight (leftover (X := K.dest z) R (K.pick z ξ)) ≤ weight (leftover (X := P.Last) R ξ) := by
  simp only [leftover,pick_stow]
  exact K.pick_weight _

omit [NeZero k] in
theorem pick_mass (v : Fin k → ℂ) (c e : Bit) (Z : CMatrix (Fin k))
    (m : ℕ) (ξ : P.Last × F × Tape k q → ℂ) :
    ∑ z, Column.mass (bundle q (K.dest z) F c e v Z) m (K.pick z ξ) ≤
      Column.mass (bundle q P.Last F c e v Z) m ξ := by
  induction m generalizing ξ with
  | zero => exact K.pick_weight _
  | succ m ih =>
    simp only [Column.mass_succ,bundle,pick_stow]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun _ _ => ih _

end Chain.Choice

end QuantumSwitch.Accuracy.Optimal.Moments
