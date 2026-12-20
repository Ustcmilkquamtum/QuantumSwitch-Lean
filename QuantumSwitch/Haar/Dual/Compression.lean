import QuantumSwitch.Haar.Dual.Kernel
import QuantumSwitch.Haar.Dual.Fixed

/-!
# Extracting the stabilizer term after trace-free compression

A fresh label tests whether a permutation fixes the distinguished leg.
Its contribution agrees exactly with the partial transpose compressed by Q.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

theorem restrict_wires (g : Perm (Fin n)) :
    restrict (wires (Option T) n g) = wires T n g := by
  rw [restrict_formula, Matrix.mul_assoc, include_natural, ← Matrix.mul_assoc,
    include_iso, Matrix.one_mul]

theorem fresh_fixed (g : Perm (Fin n)) :
    fresh (leg (wires (Option T) (n+1) (cosets n (Fin.last n,g)))) = wires T n g := by
  rw [cosets_leg, Bell.shift_last, map_one, map_one, Matrix.one_mul]
  ext x y
  rw [fresh, Matrix.submatrix_apply, amp_apply, ite_eq_left rfl]
  exact congrArg (fun M => M x y) (restrict_wires (T := T) g)

theorem fresh_moved (i : Fin n) (g : Perm (Fin n)) :
    fresh (leg (wires (Option T) (n+1) (cosets n (i.castSucc,g)))) = 0 := by
  ext x y
  rw [fresh, Matrix.submatrix_apply, leg_apply, wires_apply]
  change (if snoc none (pad n x) =
    snoc none (pad n y) ∘ (Bell.shift i.castSucc * fixLast n g).symm then _ else _) = _
  rw [ite_eq_right]
  · rfl
  intro h
  have he := congrFun h (Fin.last n)
  change snoc none (pad n x) (Fin.last n) =
    snoc none (pad n y) ((fixLast n g).symm (Bell.shift i.castSucc (Fin.last n))) at he
  rw [show (fixLast n g).symm = fixLast n g.symm from (map_inv (fixLast n) g).symm] at he
  simp [pad] at he

variable [Nonempty T]

theorem Q_algebra {M : CMatrix (Words (n+1) T)}
    (h : M ∈ Yoshida.algebra (Yoshida.permutations T (n+1))) :
    Commute (Q T n) (flip (leg M)) := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨g,rfl⟩ := hx; exact Q_flip g
  | zero => simp
  | add x y _ _ ih jh => rw [map_add, map_add]; exact ih.add_right jh
  | smul a x _ ih => rw [map_smul, map_smul]; exact ih.smul_right a

theorem compression {M : CMatrix (Words (n+1) (Option T))}
    (h : M ∈ Yoshida.algebra (Yoshida.permutations (Option T) (n+1))) :
    Q T n * flip (full (leg M)) = Q T n * amp T (fresh (leg M)) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    obtain ⟨⟨r,g⟩,rfl⟩ := (cosets n).surjective g
    change Q T n * flip (full (leg (wires _ _ _))) = Q T n * amp T (fresh (leg (wires _ _ _)))
    rw [full_leg, restrict_wires]
    induction r using Fin.lastCases with
    | last => rw [flip_fixed, fresh_fixed]
    | cast i => rw [Q_moved, fresh_moved, map_zero, Matrix.mul_zero]
  | zero =>
    simp [fresh, full]
  | add x y _ _ ih jh =>
    simp only [map_add, fresh, full, Matrix.submatrix_add, Pi.add_apply, Matrix.mul_add] at *
    rw [ih,jh]
  | smul a x _ ih =>
    simp only [map_smul, fresh, full, Matrix.submatrix_smul, Pi.smul_apply, Matrix.mul_smul] at *
    rw [ih]

theorem compressed_inverse (hn : n < Fintype.card T) :
    Q T n * flip (leg (inverse T n (Fintype.card T))) =
      Q T n * amp T (coefficient T n) := by
  have h := compression (inverse_algebra (Option T) n (Fintype.card T))
  rw [full_leg, restrict_inverse hn] at h
  exact h

end QuantumSwitch.Haar.Dual
