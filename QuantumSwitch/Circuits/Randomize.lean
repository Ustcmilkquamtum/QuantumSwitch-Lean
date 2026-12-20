import QuantumSwitch.Circuits.Basic

/-! # Classical randomization before the first query -/

open QIT
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Circuit

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X Y : Register} {Ω : Finset S}
variable {I : Type} [Fintype I] [Nonempty I]

def uniformChoice (I : Type) [Fintype I] [Nonempty I] (X : Register) :
    Instrument X (fun _ : I => X) where
  op := fun _ => (Fintype.card I : ℂ)⁻¹ • (Channel.idChannel X).map
  cp := by
    intro i
    have h : (0 : ℂ) ≤ (Fintype.card I : ℂ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      exact_mod_cast (show 0 ≤ (Fintype.card I : ℝ)⁻¹ from by positivity)
    exact Matrix.PosSemidef.smul (Channel.idChannel X).completelyPositive h
  total := by
    intro ρ
    have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [LinearMap.smul_apply, Matrix.trace_smul, (Channel.idChannel X).tracePreserving ρ,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- Sample a private uniform index and run that circuit. Each branch has
exactly the same named inventory. -/
def average (C : I → Circuit p X Y Ω) : Circuit p X Y Ω :=
  .branch (uniformChoice I X) C

theorem run_average (C : I → Circuit p X Y Ω) (U : Filling p) :
    (average C).run U = (Fintype.card I : ℂ)⁻¹ • ∑ i, (C i).run U := by
  apply LinearMap.ext
  intro ρ
  simp only [average, run, uniformChoice, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, map_smul, Finset.smul_sum]
  simp [Channel.idChannel, MatrixMap.ofKraus]

end QuantumSwitch.Circuit
