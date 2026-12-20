import QuantumSwitch.Young.Amplify
import QuantumSwitch.Young.Sectors

/-!
# Resolvent of a truncated Jucys–Murphy operator

It suffices that the shift avoid zero and the eigenvalues on the selected
paths. The inverse is again a spectral multiplier, hence commutes with the
full commutant of the permutation representation.
-/

open Matrix Equiv
open scoped Classical
noncomputable section
namespace QuantumSwitch.Young

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]
  {ρ : Perm (Fin n) →* Matrix E E ℂ}

theorem spectral_commutes (h : UnitaryRep ρ) (f : (Fin n → ℤ) → ℂ) (A : Matrix E E ℂ)
    (ha : ∀ g, Commute A (ρ g)) : Commute (spectral h f) A :=
  spectral_natural h h A (lift_X A fun i j => (ha (swap i j)).symm.eq) f

theorem cut_commutes (h : UnitaryRep ρ) (p : (Fin n → ℤ) → Prop) (A : Matrix E E ℂ)
    (ha : ∀ g, Commute A (ρ g)) : Commute (cut h p) A :=
  cut_natural h h A (lift_X A fun i j => (ha (swap i j)).symm.eq) p

theorem cut_shape_perm (h : UnitaryRep ρ) (p : YoungDiagram → Prop) (g : Perm (Fin n)) :
    Commute (cut h (p ∘ shapeOf)) (ρ g) :=
  spectral_perm h (fun μ => if p μ then 1 else 0) g

theorem resolvent (h : UnitaryRep ρ) (p : (Fin n → ℤ) → Prop) (i : Fin n)
    (a t : ℝ) (ht : t ≠ 0) (hb : ∀ x, Weight ρ x → p (word x) → t ≠ 1 + a * x i) :
    ∃ R : Matrix E E ℂ,
      (t • (1 : Matrix E E ℂ) - (1 + (a : ℂ) • X ρ i) * cut h p) * R = 1 ∧
      ∀ A : Matrix E E ℂ, (∀ g, Commute A (ρ g)) → Commute R A := by
  let f := fun z : Fin n → ℤ =>
    if p z then (t : ℂ) - (1 + (a : ℂ) * z i) else (t : ℂ)
  refine ⟨spectral h (fun z => (f z)⁻¹), ?_, spectral_commutes _ _⟩
  apply ext_joint h
  intro x v hv e
  have hx : Weight ρ x := ⟨v,hv,e⟩
  have hv' : x i • v = (word x i : ℂ) • v := by
    rw [← hx.cast_word h i]
    ext j
    simp [Complex.real_smul]
  have ha' : t • v = (t : ℂ) • v := by
    ext j
    simp [Complex.real_smul]
  have hf : f (word x) ≠ 0 := by
    unfold f
    split
    · rename_i he
      apply sub_ne_zero.mpr
      have ht' := hb x hx he
      rw [← hx.cast_word h i] at ht'
      exact_mod_cast ht'
    exact_mod_cast ht
  have hz : (t • (1 : Matrix E E ℂ) - (1 + (a : ℂ) • X ρ i) * cut h p) *ᵥ v =
      f (word x) • v := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, ha', ← mulVec_mulVec, cut_apply h p e]
    unfold f
    split
    · rw [add_mulVec, one_mulVec, smul_mulVec, e i, hv', sub_smul, add_smul,
        one_smul, mul_smul]
    rw [mulVec_zero, sub_zero]
  rw [← mulVec_mulVec, spectral_apply h _ e, mulVec_smul, hz, smul_smul,
    inv_mul_cancel₀ hf, one_smul, one_mulVec]

end QuantumSwitch.Young
