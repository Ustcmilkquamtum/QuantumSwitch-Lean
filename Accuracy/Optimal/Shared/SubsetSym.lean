import QuantumSwitch.Young.Trace
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Analysis.Matrix.Order

/-!
# The symmetric projection on a subset of tensor positions

Averaging the subgroup that fixes the complement gives a positive
orthogonal projection, equivariantly for arbitrary unitary representations.
-/

open Equiv Matrix QIT
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Young

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]
  {ρ : Perm (Fin n) →* CMatrix E} {s : Finset (Fin n)} {v : E → ℂ}

def subsetSym (ρ : Perm (Fin n) →* CMatrix E) (s : Finset (Fin n)) : CMatrix E :=
  (Fintype.card (Perm s) : ℂ)⁻¹ • ∑ g : Perm s, ρ (Perm.ofSubtype g)

theorem subsetSym_adjoint (hρ : UnitaryRep ρ) (s : Finset (Fin n)) :
    (subsetSym ρ s)ᴴ = subsetSym ρ s := by
  rw [subsetSym,conjTranspose_smul,conjTranspose_sum,star_inv₀,star_natCast]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (Perm s)) _ _ (fun g => ?_)
  rw [hρ]
  simp

theorem symmetric_action (hv : SymmetricOn ρ 1 s v) (g : Perm s) :
    ρ (Perm.ofSubtype g) *ᵥ v = v := by
  induction g using Perm.swap_induction_on with
  | one => rw [map_one,map_one,one_mulVec]
  | swap_mul g i j hij ih =>
    rw [map_mul,map_mul,← mulVec_mulVec,ih,Perm.ofSubtype_swap_eq]
    simpa only [S,one_smul] using hv i.val i.property j.val j.property
      (fun e => hij (Subtype.ext e))

theorem subsetSym_fixed (hv : SymmetricOn ρ 1 s v) : subsetSym ρ s *ᵥ v = v := by
  rw [subsetSym,smul_mulVec,sum_mulVec]
  simp_rw [symmetric_action hv]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Perm s)),one_smul]

theorem subsetSym_action (ρ : Perm (Fin n) →* CMatrix E) (s : Finset (Fin n)) (g : Perm s) :
    ρ (Perm.ofSubtype g) * subsetSym ρ s = subsetSym ρ s := by
  rw [subsetSym,Matrix.mul_smul,Matrix.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun a => ?_
  change _ = ρ (Perm.ofSubtype (g * a))
  rw [map_mul,map_mul]

theorem subsetSym_symmetric (ρ : Perm (Fin n) →* CMatrix E)
    (s : Finset (Fin n)) (v : E → ℂ) :
    SymmetricOn ρ 1 s (subsetSym ρ s *ᵥ v) := by
  intro i hi j hj _
  rw [one_smul,mulVec_mulVec,S]
  have hh := subsetSym_action ρ s (swap (⟨i,hi⟩ : s) ⟨j,hj⟩)
  rw [Perm.ofSubtype_swap_eq] at hh
  rw [hh]

theorem subsetSym_square (ρ : Perm (Fin n) →* CMatrix E) (s : Finset (Fin n)) :
    subsetSym ρ s * subsetSym ρ s = subsetSym ρ s := by
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec,subsetSym_fixed (subsetSym_symmetric _ _ _)]

theorem subsetSym_pos (hρ : UnitaryRep ρ) (s : Finset (Fin n)) :
    0 ≤ subsetSym ρ s := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self (subsetSym ρ s)
  rw [subsetSym_adjoint hρ,subsetSym_square] at hp
  exact hp.nonneg

theorem subsetSym_absorb (ρ : Perm (Fin n) →* CMatrix E)
    (s : Finset (Fin n)) (g : Perm (Fin n)) :
    subsetSym ρ (s.image g) * (ρ g * subsetSym ρ s) = ρ g * subsetSym ρ s := by
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact subsetSym_fixed ((subsetSym_symmetric _ _ _).map g)

theorem subsetSym_natural (hρ : UnitaryRep ρ) (s : Finset (Fin n)) (g : Perm (Fin n)) :
    subsetSym ρ (s.image g) * ρ g = ρ g * subsetSym ρ s := by
  have he : (s.image g).image (g⁻¹ : Perm (Fin n)) = s := by
    ext i
    simp
  have hr := subsetSym_absorb ρ (s.image g) g⁻¹
  rw [he] at hr
  have hr' := congrArg Matrix.conjTranspose hr
  rw [conjTranspose_mul,conjTranspose_mul,subsetSym_adjoint hρ,
    subsetSym_adjoint hρ,hρ,inv_inv,
    Matrix.mul_assoc] at hr'
  exact hr'.symm.trans (subsetSym_absorb ρ s g)

def symTotal (ρ : Perm (Fin n) →* CMatrix E) (r : ℕ) : CMatrix E :=
  ∑ s ∈ Finset.univ.powersetCard r, subsetSym ρ s

theorem symTotal_pos (hρ : UnitaryRep ρ) (r : ℕ) : 0 ≤ symTotal ρ r :=
  Finset.sum_nonneg (fun _ _ => subsetSym_pos hρ _)

theorem symTotal_commute (hρ : UnitaryRep ρ) (r : ℕ) (g : Perm (Fin n)) :
    Commute (symTotal ρ r) (ρ g) := by
  unfold Commute SemiconjBy symTotal
  rw [Matrix.sum_mul,Matrix.mul_sum]
  symm
  refine Finset.sum_equiv (Equiv.finsetCongr g) ?_ ?_
  · intro s
    simp only [Finset.mem_powersetCard,Finset.subset_univ,true_and,Equiv.finsetCongr_apply,
      Finset.card_map]
  · intro s _
    simpa [Equiv.finsetCongr_apply,Finset.map_eq_image] using (subsetSym_natural hρ s g).symm

theorem symTotal_tensor (r : ℕ) (A : CMatrix E)
    (ha : ∀ g, Commute A (ρ g)) : Commute A (symTotal ρ r) := by
  unfold Commute SemiconjBy symTotal
  rw [Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [subsetSym,Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_mul,Matrix.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun g _ => (ha _).eq)

end QuantumSwitch.Accuracy.Optimal.Shared
