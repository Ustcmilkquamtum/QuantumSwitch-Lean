import QuantumSwitch.Young.Bell.Basic

/-!
# Blocks of the Bell Gram matrix

The diagonal blocks are identities. In an off-diagonal block the two
vacant positions are exchanged, and the amplitude is 1/d. The formula
holds for every finite nonempty alphabet.
-/

namespace QuantumSwitch.Young.Bell

open Matrix Finset

noncomputable section

variable (T : Type) [Fintype T] [DecidableEq T] {n : ℕ}

def fill (r : Fin n) (x : T) (u : Rest T r) : Words n T :=
  (Equiv.funSplitAt r T).symm (x,u)

omit [Fintype T] [DecidableEq T] in
@[simp] theorem fill_self (r : Fin n) (x : T) (u : Rest T r) :
    fill T r x u r = x :=
  congrArg Prod.fst ((Equiv.funSplitAt r T).apply_symm_apply (x,u))

omit [Fintype T] [DecidableEq T] in
@[simp] theorem restrict_fill (r : Fin n) (x : T) (u : Rest T r) :
    restrict T r (fill T r x u) = u :=
  congrArg Prod.snd ((Equiv.funSplitAt r T).apply_symm_apply (x,u))

omit [Fintype T] [DecidableEq T] in
theorem fill_other (r : Fin n) (x : T) (u : Rest T r) {s : Fin n} (hs : s ≠ r) :
    fill T r x u s = u ⟨s,hs⟩ :=
  congrFun (restrict_fill T r x u) ⟨s,hs⟩

def swapVacancy (r s : Fin n) : {j : Fin n // j ≠ s} ≃ {j : Fin n // j ≠ r} where
  toFun j := ⟨Equiv.swap r s j, by
    intro h
    exact j.property ((Equiv.swap r s).injective (h.trans (Equiv.swap_apply_right r s).symm))⟩
  invFun j := ⟨Equiv.swap r s j, by
    intro h
    exact j.property ((Equiv.swap r s).injective (h.trans (Equiv.swap_apply_left r s).symm))⟩
  left_inv _ := Subtype.ext (Equiv.swap_apply_self _ _ _)
  right_inv _ := Subtype.ext (Equiv.swap_apply_self _ _ _)

def exchange (r s : Fin n) : Rest T r ≃ Rest T s where
  toFun u := u ∘ swapVacancy r s
  invFun v := v ∘ (swapVacancy r s).symm
  left_inv u := funext fun j => congrArg u ((swapVacancy r s).apply_symm_apply j)
  right_inv v := funext fun j => congrArg v ((swapVacancy r s).symm_apply_apply j)

omit [Fintype T] [DecidableEq T] in
theorem exchange_entry {r s : Fin n} (u : Rest T r) (j : {i : Fin n // i ≠ s}) :
    exchange T r s u j = u (swapVacancy r s j) := rfl

omit [Fintype T] [DecidableEq T] in
theorem restrict_exchange {r s : Fin n} (hrs : r ≠ s) (u : Rest T r) :
    restrict T s (fill T r (u ⟨s, hrs.symm⟩) u) = exchange T r s u := by
  funext j
  rw [exchange_entry]
  change fill T r _ u j = _
  by_cases hj : (j : Fin n) = r
  · rw [hj, fill_self]
    exact congrArg u (Subtype.ext (by simp [swapVacancy, hj]))
  · rw [fill_other T r _ u hj]
    exact congrArg u (Subtype.ext (Equiv.swap_apply_of_ne_of_ne hj j.property).symm)

variable {T}

theorem J_gram (r s : Fin n) (u : Rest T r) (v : Rest T s) :
    ((J T r)ᴴ * J T s) u v =
      ∑ x : T, if x = fill T r x u s ∧ restrict T s (fill T r x u) = v
        then (Fintype.card T : ℂ)⁻¹ else 0 := by
  have hs : (Real.sqrt (Fintype.card T) : ℂ) ^ 2 = (Fintype.card T : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card T))
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Equiv.funSplitAt r T).symm.sum_comp, Fintype.sum_prod_type]
  change (∑ y, ∑ w, star (J T r (x,fill T r y w) u) * J T s (x,fill T r y w) v) = _
  rw [sum_eq_single x]
  · rw [sum_eq_single u]
    · simp [← pow_two, inv_pow, hs]
    · intro w _ hw
      simp [hw]
    · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem J_isometry [Nonempty T] (r : Fin n) :
    (J T r)ᴴ * J T r = 1 := by
  have hd : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext u v
  by_cases h : u = v <;> simp [J_gram, Matrix.one_apply, h, hd]

theorem J_offdiag {r s : Fin n} (hrs : r ≠ s) (u : Rest T r) (v : Rest T s) :
    ((J T r)ᴴ * J T s) u v =
      if exchange T r s u = v then (Fintype.card T : ℂ)⁻¹ else 0 := by
  rw [J_gram]
  simp_rw [fill_other T r _ u hrs.symm, ite_and]
  simp [restrict_exchange T hrs u]

end

end QuantumSwitch.Young.Bell
