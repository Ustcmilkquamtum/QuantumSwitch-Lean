import Accuracy.Optimal.Shared.SubsetSym
import Accuracy.Optimal.Moderate.Resolved
import Mathlib.GroupTheory.Perm.Finite

/-!
# Adding a tensor position to a symmetric subset

The coset calculation is independent of the tensor dimension and applies
to any unitary representation, including one with an arbitrary spectator.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Young Shared Equiv

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]
  {ρ : Perm (Fin n) →* CMatrix E} {I : Finset (Fin n)} {t : Fin n} {w : E → ℂ}

theorem symmetry_fixes (hw : SymmetricOn ρ 1 I w) (σ : Perm (Fin n))
    (hσ : ∀ i, i ∉ I → σ i = i) : ρ σ *ᵥ w = w := by
  have he : σ ∈ (Perm.ofSubtype : Perm I →* Perm (Fin n)).range :=
    Perm.mem_range_ofSubtype_iff.mpr (fun i hi => by
      change i ∈ I
      by_contra h
      exact (Perm.mem_support.mp hi) (hσ i h))
  obtain ⟨g,rfl⟩ := he
  exact symmetric_action hw g

def transSum (ρ : Perm (Fin n) →* CMatrix E) (I : Finset (Fin n)) (t : Fin n)
    (w : E → ℂ) : E → ℂ := ∑ x ∈ insert t I, ρ (swap t x) *ᵥ w

theorem trans_covariant (hw : SymmetricOn ρ 1 I w)
    (σ : Perm (Fin n)) (hσ : ∀ i, i ∉ insert t I → σ i = i)
    {x : Fin n} (hx : x ∈ insert t I) (hsx : σ x ∈ insert t I) :
    ρ σ *ᵥ (ρ (swap t x) *ᵥ w) = ρ (swap t (σ x)) *ᵥ w := by
  let τ := swap t (σ x) * (σ * swap t x)
  have he : ρ τ *ᵥ w = w := by
    apply symmetry_fixes hw
    intro i hi
    by_cases hit : i = t
    · subst i
      simp [τ]
    have hn : i ∉ insert t I := by simp [hit,hi]
    have hix : i ≠ x := fun h => hn (h ▸ hx)
    have hiy : i ≠ σ x := fun h => hn (h ▸ hsx)
    simp [τ,swap_apply_of_ne_of_ne hit hix,hσ i hn,swap_apply_of_ne_of_ne hit hiy]
  have h := congrArg ((ρ (swap t (σ x))).mulVec) he
  rw [mulVec_mulVec,← map_mul] at h
  simpa only [τ,← mul_assoc,swap_mul_self,mul_one,one_mul,map_mul,← mulVec_mulVec] using h

theorem trans_symmetric (hw : SymmetricOn ρ 1 I w) (t : Fin n) :
    SymmetricOn ρ 1 (insert t I) (transSum ρ I t w) := by
  intro i hi j hj _
  let σ := swap i j
  have hσ (x : Fin n) (hx : x ∉ insert t I) : σ x = x := by
    exact swap_apply_of_ne_of_ne (fun h => hx (h ▸ hi)) (fun h => hx (h ▸ hj))
  have hmem (x : Fin n) : x ∈ insert t I ↔ σ x ∈ insert t I := by
    by_cases h : x ∈ insert t I
    · refine iff_of_true h ?_
      by_contra hx
      exact hx ((σ.injective (hσ _ hx)).symm ▸ h)
    · rw [hσ x h]
  rw [S,one_smul,transSum,Matrix.mulVec_sum]
  exact Finset.sum_equiv σ hmem (fun x hx => trans_covariant hw σ hσ hx ((hmem x).mp hx))

theorem trans_average (hw : SymmetricOn ρ 1 I w) (hρ : UnitaryRep ρ)
    (ht : t ∉ I) :
    transSum ρ I t w = (I.card + 1 : ℕ) • (subsetSym ρ (insert t I) *ᵥ w) := by
  have he (x : Fin n) (hx : x ∈ insert t I) :
      subsetSym ρ (insert t I) * ρ (swap t x) = subsetSym ρ (insert t I) := by
    have hh := subsetSym_action ρ (insert t I)
      (swap (⟨t,Finset.mem_insert_self _ _⟩ : ↥(insert t I)) ⟨x,hx⟩)
    rw [Perm.ofSubtype_swap_eq] at hh
    have ha := congrArg Matrix.conjTranspose hh
    rw [Matrix.conjTranspose_mul,hρ,subsetSym_adjoint hρ,swap_inv] at ha
    exact ha
  rw [← subsetSym_fixed (trans_symmetric hw t),transSum,Matrix.mulVec_sum]
  simp_rw [mulVec_mulVec]
  rw [Finset.sum_congr rfl (fun x hx => congrArg (fun A : CMatrix E => A *ᵥ w) (he x hx)),
    Finset.sum_const,Finset.card_insert_of_notMem ht]


end QuantumSwitch.Accuracy.Optimal.Moderate
