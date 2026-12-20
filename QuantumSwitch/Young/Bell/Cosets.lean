import QuantumSwitch.Young.Restriction

/-!
# Coordinates on the occupied positions

For vacancy r we order the remaining positions by swapping r with the last
position. This also fixes a transversal of the point stabilizer.
-/

open Equiv
noncomputable section
namespace QuantumSwitch.Young.Bell

variable {n : ℕ}

theorem fixLast_injective (n : ℕ) : Function.Injective (fixLast n) := by
  intro g h he
  apply Equiv.ext
  intro i
  have hi := DFunLike.congr_fun he i.castSucc
  rw [fixLast_cast,fixLast_cast] at hi
  exact Fin.castSucc_injective _ hi

theorem fixed_exists (g : Perm (Fin (n+1))) (hg : g (Fin.last n) = Fin.last n) :
    ∃ h : Perm (Fin n), fixLast n h = g := by
  let e := finSuccAboveEquiv (Fin.last n)
  let h : Perm {i : Fin (n+1) // i ≠ Fin.last n} :=
    { toFun := fun i => ⟨g i, fun he => i.2 (g.injective (he.trans hg.symm))⟩
      invFun := fun i => ⟨g.symm i, fun he => i.2 ((g.symm_apply_eq.mp he).trans hg)⟩
      left_inv := fun i => Subtype.ext (g.symm_apply_apply _)
      right_inv := fun i => Subtype.ext (g.apply_symm_apply _) }
  refine ⟨e.symm.permCongr h, ?_⟩
  apply Equiv.ext
  intro i
  induction i using Fin.lastCases with
  | last => rw [fixLast_top,hg]
  | cast i =>
    rw [fixLast_cast]
    have he : ∀ k, (e k).val = k.castSucc := by
      intro k
      unfold e
      rw [finSuccAboveEquiv_apply]
      simp
    rw [← he,permCongr_apply,Equiv.symm_symm,e.apply_symm_apply]
    change g (e i).val = _
    rw [he]

def shift (r : Fin (n+1)) : Perm (Fin (n+1)) := swap (Fin.last n) r

@[simp] theorem shift_first (r : Fin (n+1)) : shift r (Fin.last n) = r := swap_apply_left _ _
@[simp] theorem shift_self (r : Fin (n+1)) : shift r r = Fin.last n := swap_apply_right _ _
@[simp] theorem shift_last (n : ℕ) : shift (Fin.last n) = 1 := swap_self _
@[simp] theorem shift_sq (r : Fin (n+1)) : shift r * shift r = 1 := swap_mul_self _ _

def occupied (g : Perm (Fin (n+1))) (r : Fin (n+1)) : Perm (Fin n) :=
  (fixed_exists (shift (g r) * g * shift r) (by simp)).choose

theorem occupied_spec (g : Perm (Fin (n+1))) (r : Fin (n+1)) :
    fixLast n (occupied g r) = shift (g r) * g * shift r :=
  (fixed_exists (shift (g r) * g * shift r) (by simp)).choose_spec

theorem shift_occupied (g : Perm (Fin (n+1))) (r : Fin (n+1)) :
    shift (g r) * fixLast n (occupied g r) = g * shift r := by
  rw [occupied_spec,← mul_assoc,← mul_assoc,shift_sq,one_mul]

@[simp] theorem occupied_one (r : Fin (n+1)) : occupied 1 r = 1 := by
  apply fixLast_injective n
  simp [occupied_spec]

@[simp] theorem occupied_shift (r : Fin (n+1)) : occupied (shift r) (Fin.last n) = 1 := by
  apply fixLast_injective n
  simp [occupied_spec]

@[simp] theorem occupied_fix (g : Perm (Fin n)) : occupied (fixLast n g) (Fin.last n) = g := by
  apply fixLast_injective n
  simp [occupied_spec]

theorem occupied_mul (g h : Perm (Fin (n+1))) (r : Fin (n+1)) :
    occupied (g*h) r = occupied g (h r) * occupied h r := by
  apply fixLast_injective n
  rw [map_mul, occupied_spec (g*h),occupied_spec g, Perm.mul_apply, mul_assoc _ (shift (h r)),
    shift_occupied]
  simp only [mul_assoc]

end QuantumSwitch.Young.Bell
