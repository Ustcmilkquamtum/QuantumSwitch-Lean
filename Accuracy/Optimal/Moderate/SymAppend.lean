import Accuracy.Optimal.Moderate.Coset

/-!
# One-step compression of the symmetric projector
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Young Shared Equiv

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]
  {ρ : Perm (Fin n) →* CMatrix E} {I : Finset (Fin n)} {t : Fin n} {w : E → ℂ}

theorem sym_score (hρ : UnitaryRep ρ) (I : Finset (Fin n)) (w : E → ℂ) :
    overlap w (subsetSym ρ I *ᵥ w) = (weight (subsetSym ρ I *ᵥ w) : ℂ) := by
  have he := adjoint_pair (subsetSym ρ I) w (subsetSym ρ I *ᵥ w)
  rw [subsetSym_adjoint hρ,mulVec_mulVec,subsetSym_square,overlap_self] at he
  exact he

theorem sym_absorb (hρ : UnitaryRep ρ) {J : Finset (Fin n)} (hI : I ⊆ J) :
    subsetSym ρ J * subsetSym ρ I = subsetSym ρ J := by
  have hh : subsetSym ρ I * subsetSym ρ J = subsetSym ρ J := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec]
    exact subsetSym_fixed (fun i hi j hj => subsetSym_symmetric _ _ _ i (hI hi) j (hI hj))
  have he := congrArg Matrix.conjTranspose hh
  rw [Matrix.conjTranspose_mul,subsetSym_adjoint hρ,subsetSym_adjoint hρ] at he
  exact he

def symRate (k r : ℕ) : ℝ := (1 + r * (k : ℝ)⁻¹) / (r + 1 : ℝ)

theorem symRate_nonneg (k r : ℕ) : 0 ≤ symRate k r := by
  unfold symRate
  positivity

theorem sym_append (k : ℕ) (hρ : UnitaryRep ρ) (hw : SymmetricOn ρ 1 I w)
    (ht : t ∉ I) (he : ∀ i ∈ I,
      (overlap w (ρ (swap t i) *ᵥ w)).re ≤ (k : ℝ)⁻¹ * weight w) :
    weight (subsetSym ρ (insert t I) *ᵥ w) ≤ symRate k I.card * weight w := by
  have ha := congrArg (fun v : E → ℂ => (overlap w v).re) (trans_average hw hρ ht)
  rw [transSum,overlap_sum_right,Complex.re_sum,Finset.sum_insert ht,show swap t t = (1 : Perm (Fin n)) from swap_self _,map_one,
    one_mulVec,overlap_self,Complex.ofReal_re,← Nat.cast_smul_eq_nsmul ℂ,
    overlap_smul_right,sym_score hρ] at ha
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
    Complex.add_re,Complex.one_re,mul_zero,sub_zero,Nat.cast_add,Nat.cast_one] at ha
  rw [symRate,div_mul_eq_mul_div,le_div_iff₀' (by positivity : 0 < (I.card : ℝ)+1),← ha]
  refine (add_le_add (le_refl _) (Finset.sum_le_sum he)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)


end QuantumSwitch.Accuracy.Optimal.Moderate
