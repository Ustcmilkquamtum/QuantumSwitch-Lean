import Accuracy.Lower.Past.Copies

/-!
# The centered prefix test for an arbitrary linear observation
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

variable {k n r : ℕ} {s : Fin n} {V : Type} [Fintype V]
  (L : (Head k s → ℂ) →ₗ[ℂ] (V → ℂ))

def energy : CMatrix (Head k s) :=
  (LinearMap.toMatrix' L)ᴴ * LinearMap.toMatrix' L

theorem energy_value (v : Head k s → ℂ) :
    overlap v (energy L *ᵥ v) = (weight (L v) : ℂ) := by
  rw [energy,gram_energy,LinearMap.toMatrix'_mulVec]

theorem energy_entry (x y : Head k s) :
    energy L x y = overlap (L (Pi.single x 1)) (L (Pi.single y 1)) := by
  simp only [energy,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    LinearMap.toMatrix'_apply,overlap]

variable [NeZero k]

theorem centered_trace (x y : Head k s) :
    ∑ j, (energy L - energy (copies L)) (setY x j) (setY y j) = 0 := by
  have hk : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  simp only [Matrix.sub_apply,energy_entry,copies_singles,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ hk,one_mul,sub_self]

theorem centered_energy (G : Experiment k r n) (C : Protocol k n)
    (ω : I s → Flag) (hω : ω (endAt s) = replace) (b : Bit) (S : Mask) :
    (∑ d : Address, ∑ t : Tail C s,
      (weight (L (slice C s ω t (piece (G.actual C) b S d))) -
        weight (copies L (slice C s ω t (piece (G.actual C) b S d))))) = 0 := by
  have he := centered G C s ω hω b S (energy L - energy (copies L)) (centered_trace L)
  simp only [Matrix.sub_mulVec,overlap_sub_right,energy_value,← Complex.ofReal_sub,
    ← Complex.ofReal_sum,Complex.ofReal_eq_zero] at he
  exact he

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
