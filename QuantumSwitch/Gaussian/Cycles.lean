import QuantumSwitch.Gaussian.Centered
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Cycle counts, including fixed points, and the dimension gain after centering -/

open Equiv Finset
noncomputable section
namespace QuantumSwitch.Gaussian

variable {A : Type} [Fintype A]

abbrev Orbits (σ : Perm A) := Quotient (Perm.SameCycle.setoid σ)

def orbitClass (σ : Perm A) (i : A) : Orbits σ := Quotient.mk _ i

def cycles (σ : Perm A) : ℕ := Nat.card (Orbits σ)

omit [Fintype A] in
theorem same_orbit (σ : Perm A) (i : A) : orbitClass σ i = orbitClass σ (σ i) :=
  Quotient.sound (Perm.SameCycle.apply_right (Perm.SameCycle.refl σ i))

theorem cycles_le (σ : Perm A) : cycles σ ≤ Fintype.card A := by
  classical
  let := Fintype.ofFinite (Orbits σ)
  rw [cycles,Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective (orbitClass σ) (fun q => Quotient.exists_rep q)

variable [DecidableEq A]

def credit (σ : Perm A) (i : A) : ℕ := if σ i = i then 2 else 1

theorem cycle_credit (σ : Perm A) : 2 * cycles σ ≤ ∑ i, credit σ i := by
  classical
  let := Fintype.ofFinite (Orbits σ)
  rw [cycles,Nat.card_eq_fintype_card,Nat.mul_comm,← card_univ,← smul_eq_mul,
    ← sum_const,← sum_fiberwise univ (orbitClass σ) (credit σ)]
  refine sum_le_sum fun q _ => ?_
  obtain ⟨i,rfl⟩ := Quotient.exists_rep q
  let s := univ.filter (fun x => orbitClass σ x = orbitClass σ i)
  have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hj : σ i ∈ s := mem_filter.mpr ⟨mem_univ _,(same_orbit σ i).symm⟩
  change 2 ≤ ∑ j ∈ s, credit σ j
  by_cases h : σ i = i
  · exact le_trans (by simp [credit,h]) (single_le_sum (f := credit σ) (fun _ _ => Nat.zero_le _) hi)
  have hsub : ({σ i,i} : Finset A) ⊆ s := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hj
    rwa [mem_singleton.mp hx]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  rw [sum_pair h]
  unfold credit
  split_ifs <;> omega

theorem three_cycles (σ τ : Perm A) (h : survives σ τ) :
    cycles σ + cycles τ + cycles (σ⁻¹*τ) ≤ 2 * Fintype.card A := by
  have he (i : A) : credit σ i + credit τ i + credit (σ⁻¹*τ) i ≤ 4 := by
    have ht := h i
    have hm : (σ⁻¹*τ) i = i ↔ τ i = σ i := σ.symm_apply_eq
    unfold credit
    simp only [hm]
    split_ifs <;> grind
  have hh := sum_le_sum (s := univ) fun i _ => he i
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hh
  have h₁ := cycle_credit σ
  have h₂ := cycle_credit τ
  have h₃ := cycle_credit (σ⁻¹*τ)
  omega

end QuantumSwitch.Gaussian
