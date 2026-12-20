import QuantumSwitch.Young.Restriction
import QuantumSwitch.Young.Resolvent

/-!
# The one-box rule on an arbitrary unitary representation

No irreducibility or dimension hypothesis is imposed on the representation.
-/

open Matrix Equiv
open scoped Classical
noncomputable section
namespace QuantumSwitch.Young

variable {n : ℕ} {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  {ρ : Perm (Fin (n+1)) →* Matrix E E ℂ} {σ : Perm (Fin n) →* Matrix F F ℂ}
  (h : UnitaryRep ρ) (μ ν : YoungDiagram)

theorem restriction_orthogonal (hb : ¬Branch μ ν) :
    sector h ν * sector h.subgroup μ = 0 := by
  apply ext_joint h
  intro x v hv e
  have hx : Weight ρ x := ⟨v,hv,e⟩
  rw [← mulVec_mulVec, sector_apply _ _ e.trim, zero_mulVec]
  split
  · rename_i he
    rw [sector_apply _ _ e]
    split
    · rename_i he'
      subst μ ν
      exact (hb ⟨_,hx.branch h⟩).elim
    rfl
  exact mulVec_zero _

theorem restriction_X :
    X ρ (Fin.last n) * (sector h ν * sector h.subgroup μ) =
      ((total ν - total μ : ℤ) : ℂ) • (sector h ν * sector h.subgroup μ) := by
  apply ext_joint h
  intro x v hv e
  have hx : Weight ρ x := ⟨v,hv,e⟩
  rw [← mulVec_mulVec, smul_mulVec, ← mulVec_mulVec, sector_apply _ _ e.trim]
  split
  · rename_i he
    rw [sector_apply _ _ e]
    split
    · rename_i he'
      subst μ ν
      rw [e _,hx.last h]
      ext a
      simp [Complex.real_smul]
    rw [mulVec_zero, smul_zero]
  rw [mulVec_zero, mulVec_zero, smul_zero]

theorem subgroup_sector_commutes :
    Commute (sector h.subgroup μ) (sector h ν) :=
  cut_commutes h.subgroup _ _ fun g => sector_perm h _ (fixLast n g)

theorem restriction_map (h' : UnitaryRep σ) (D : Matrix E F ℂ)
    (hd : ∀ g, ρ (fixLast n g) * D = D * σ g) :
    sector h.subgroup μ * D = D * sector h' μ :=
  cut_natural h' h.subgroup D (lift_X D (fun i j => hd (swap i j))) _

theorem map_orthogonal (h' : UnitaryRep σ) (D : Matrix E F ℂ)
    (hd : ∀ g, ρ (fixLast n g) * D = D * σ g) (hb : ¬Branch μ ν) :
    sector h ν * D * sector h' μ = 0 := by
  rw [Matrix.mul_assoc, ← restriction_map h μ h' D hd, ← Matrix.mul_assoc,
    restriction_orthogonal h μ ν hb, Matrix.zero_mul]

theorem map_X (h' : UnitaryRep σ) (D : Matrix E F ℂ)
    (hd : ∀ g, ρ (fixLast n g) * D = D * σ g) :
    X ρ (Fin.last n) * (sector h ν * D * sector h' μ) =
      ((total ν - total μ : ℤ) : ℂ) • (sector h ν * D * sector h' μ) := by
  rw [Matrix.mul_assoc (sector h ν), ← restriction_map h μ h' D hd,
    ← Matrix.mul_assoc (sector h ν), ← Matrix.mul_assoc, restriction_X, Matrix.smul_mul]

end QuantumSwitch.Young
