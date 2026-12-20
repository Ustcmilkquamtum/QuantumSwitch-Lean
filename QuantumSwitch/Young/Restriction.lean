import QuantumSwitch.Young.Sectors

/-! # Restriction to the subgroup fixing the last position -/

open Equiv Matrix
noncomputable section
namespace QuantumSwitch.Young

variable {n : ℕ}

def fixLast (n : ℕ) : Perm (Fin n) →* Perm (Fin (n+1)) :=
  Perm.extendDomainHom (finSuccAboveEquiv (Fin.last n))

@[simp] theorem fixLast_cast (g : Perm (Fin n)) (i : Fin n) :
    fixLast n g i.castSucc = (g i).castSucc := by
  have he := Perm.extendDomain_apply_image g (finSuccAboveEquiv (Fin.last n)) i
  simp only [finSuccAboveEquiv_apply, Fin.succAbove_last] at he
  exact he

@[simp] theorem fixLast_top (g : Perm (Fin n)) :
    fixLast n g (Fin.last n) = Fin.last n :=
  Perm.extendDomain_apply_not_subtype g (finSuccAboveEquiv (Fin.last n)) (not_not.mpr rfl)

@[simp] theorem fixLast_swap (i j : Fin n) :
    fixLast n (swap i j) = swap i.castSucc j.castSucc := by
  apply Equiv.ext
  intro k
  induction k using Fin.lastCases with
  | last =>
    rw [fixLast_top, swap_apply_of_ne_of_ne i.castSucc_lt_last.ne' j.castSucc_lt_last.ne']
  | cast k =>
    rw [fixLast_cast]
    exact Fin.castSucc_injective _ |>.map_swap i j k

variable {E : Type} [Fintype E] [DecidableEq E]
  {ρ : Perm (Fin (n+1)) →* Matrix E E ℂ} {x : Fin (n+1) → ℝ} {v : E → ℂ}

abbrev subgroup (ρ : Perm (Fin (n+1)) →* Matrix E E ℂ) := ρ.comp (fixLast n)

theorem UnitaryRep.subgroup (h : UnitaryRep ρ) : UnitaryRep (Young.subgroup ρ) := by
  intro g
  change (ρ (fixLast n g))ᴴ = ρ (fixLast n g⁻¹)
  rw [h, map_inv (fixLast n) g]

theorem subgroup_X (ρ : Perm (Fin (n+1)) →* Matrix E E ℂ) (i : Fin n) :
    X (subgroup ρ) i = X ρ i.castSucc := by
  rw [X, X, ← Fin.finsetImage_castSucc_Iio, Finset.sum_image (Fin.castSucc_injective n).injOn]
  simp only [S, subgroup, MonoidHom.comp_apply, fixLast_swap]

theorem subgroup_omega (ρ : Perm (Fin (n+1)) →* Matrix E E ℂ) :
    Ω ρ = Ω (subgroup ρ) + X ρ (Fin.last n) := by
  rw [Ω, Fin.sum_univ_castSucc, Ω]
  simp only [subgroup_X]

abbrev trim {α : Type} (z : Fin (n+1) → α) : Fin n → α := fun i => z i.castSucc

theorem Joint.trim (e : Joint ρ x v) :
    Joint (subgroup ρ) (Young.trim x) v := by
  intro i
  rw [subgroup_X]
  exact e i.castSucc

theorem Weight.trim (hx : Weight ρ x) : Weight (subgroup ρ) (Young.trim x) := by
  obtain ⟨v,hv,e⟩ := hx
  exact ⟨v,hv,e.trim⟩

theorem count_trim (z : Fin (n+1) → ℤ) (a : ℤ) :
    count (trim z) n a = count z n a := by
  have he : occurrences z n a = (occurrences (trim z) n a).image Fin.castSucc := by
    ext i
    induction i using Fin.lastCases with
    | last =>
      simp only [mem_occurrences, Fin.val_last, lt_self_iff_false, false_and, Finset.mem_image]
      exact iff_of_false id (by rintro ⟨j,_,hj⟩; exact j.castSucc_lt_last.ne hj)
    | cast i =>
      simp [mem_occurrences, trim]
  rw [count, count, he, Finset.card_image_of_injective _ (Fin.castSucc_injective _)]

theorem initial_trim {z : Fin (n+1) → ℤ} (h : Admissible z) (h' : Admissible (trim z)) :
    h.initial n = h'.shape := by
  apply SetLike.ext
  intro p
  rw [h.mem_initial, earlier_cell, h'.mem_shape, count_trim]

theorem Weight.branch (hx : Weight ρ x) (h : UnitaryRep ρ) :
    Adds (diagram (Young.trim x)) (diagram x) (cell (word x) (Fin.last n)) := by
  have hz := hx.admissible h
  have hp := hx.trim.admissible h.subgroup
  rw [hx.diagram_eq h, hx.trim.diagram_eq h.subgroup]
  have he : (hx.trim.admissible h.subgroup).shape = hz.initial n := (initial_trim hz hp).symm
  rw [he]
  exact ⟨hz.cell_new (Fin.last n),hz.initial_step (Fin.last n)⟩

theorem Weight.last (hx : Weight ρ x) (h : UnitaryRep ρ) :
    x (Fin.last n) =
      ((total (diagram x) - total (diagram (Young.trim x)) : ℤ) : ℝ) := by
  rw [(hx.branch h).total, add_sub_cancel_left, content_cell, hx.cast_word h]

end QuantumSwitch.Young
