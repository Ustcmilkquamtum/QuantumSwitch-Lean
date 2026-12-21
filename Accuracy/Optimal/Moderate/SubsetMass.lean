import Accuracy.Optimal.Moderate.FreshStep

/-!
# Subset masses on a branching experiment

At each step the old masses are nonincreasing in aggregate. Each new
subset has a unique final position, and is charged only to branches
which actually submitted the new position.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Young Shared Equiv Function

variable {n k : ℕ} {G : Type}

variable {I : Finset (Fin n)} {t : Fin n}

theorem subsets_succ (ht : t ∉ I) (r : ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ J ∈ (insert t I).powersetCard (r+1), f J =
      ∑ J ∈ I.powersetCard (r+1), f J +
      ∑ J ∈ I.powersetCard r, f (insert t J) := by
  have hne {J : Finset (Fin n)} {l : ℕ} (hJ : J ∈ I.powersetCard l) :
      t ∉ J := fun he => ht ((Finset.mem_powersetCard.mp hJ).1 he)
  have hd : Disjoint (I.powersetCard (r+1)) ((I.powersetCard r).image (insert t)) := by
    rw [Finset.disjoint_left]
    intro J hJ hs
    obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp hs
    exact hne hJ (Finset.mem_insert_self _ _)
  rw [Finset.powersetCard_succ_insert ht,Finset.sum_union hd,Finset.sum_image]
  intro J hJ K hK he
  simpa only [Finset.erase_insert (hne hJ),Finset.erase_insert (hne hK)] using
    congrArg (fun S : Finset (Fin n) => S.erase t) he

def submit (b : Bool) (t : Fin n) (I : Finset (Fin n)) : Finset (Fin n) :=
  if b then insert t I else I

theorem subsets_submit (ht : t ∉ I) (b : Bool) (r : ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ J ∈ (submit b t I).powersetCard (r+1), f J =
      ∑ J ∈ I.powersetCard (r+1), f J +
      ∑ J ∈ I.powersetCard r, if b then f (insert t J) else 0 := by
  cases b <;> simp [submit,subsets_succ ht]

theorem subsets_step {R : Type} [Fintype R] (ht : t ∉ I) (r : ℕ)
    (b : R → Bool) (f : R → Finset (Fin n) → ℝ) (g : Finset (Fin n) → ℝ) (a : ℝ)
    (hold : ∀ J ⊆ I, ∑ j, f j J ≤ g J)
    (hnew : ∀ J ⊆ I, J.card = r → (∑ j, if b j then f j (insert t J) else 0) ≤ a * g J) :
    ∑ j, ∑ J ∈ (submit (b j) t I).powersetCard (r+1), f j J ≤
      ∑ J ∈ I.powersetCard (r+1), g J + a * ∑ J ∈ I.powersetCard r, g J := by
  simp_rw [subsets_submit ht]
  rw [Finset.sum_add_distrib,Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := I.powersetCard r),Finset.mul_sum]
  exact add_le_add
    (Finset.sum_le_sum fun J hJ => hold J (Finset.mem_powersetCard.mp hJ).1)
    (Finset.sum_le_sum fun J hJ => hnew J (Finset.mem_powersetCard.mp hJ).1
      (Finset.mem_powersetCard.mp hJ).2)

variable [Fintype G] [DecidableEq G]

def symMass (whole : Bool) (I : Finset (Fin n)) (r : ℕ) (u : Table n k G) : ℝ :=
  ∑ J ∈ I.powersetCard r, weight (averaging whole J u)

theorem symMass_zero (whole : Bool) (I : Finset (Fin n)) (u : Table n k G) :
    symMass whole I 0 u = weight u := by
  have h : Young.SymmetricOn (shufRep n k G whole) 1 ∅ u := by
    intro i hi
    simp at hi
  rw [symMass,Finset.powersetCard_zero,Finset.sum_singleton,averaging,subsetSym_fixed h]

theorem symMass_empty (whole : Bool) (r : ℕ) (u : Table n k G) :
    symMass whole ∅ (r+1) u = 0 := by
  rw [symMass,Finset.powersetCard_eq_empty.mpr (by simp),Finset.sum_empty]

theorem symMass_mono (whole : Bool) {J : Finset (Fin n)} (h : I ⊆ J)
    (r : ℕ) (u : Table n k G) : symMass whole I r u ≤ symMass whole J r u := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro K hK
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hK).1.trans h,
      (Finset.mem_powersetCard.mp hK).2⟩
  · exact fun _ _ _ => weight_nonneg _


end QuantumSwitch.Accuracy.Optimal.Moderate
