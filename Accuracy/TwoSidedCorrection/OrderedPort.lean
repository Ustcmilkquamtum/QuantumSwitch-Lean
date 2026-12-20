import QuantumSwitch.Young.Bell.Last

/-!
# Bell insertion with the required residual ordering

The vacant position s is filled from the last position. Every other
coordinate follows the increasing injection s.succAbove, so the residual
labels have exactly the order specified for Z in (82).
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Equiv Young Young.Bell
open scoped Kronecker

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def order (s : Fin (n+1)) : Perm (Fin (n+1)) :=
  (finSuccEquiv' (Fin.last n)).trans (finSuccEquiv' s).symm

@[simp] theorem order_last (s : Fin (n+1)) : order s (Fin.last n) = s := by
  simp [order]

@[simp] theorem order_cast (s : Fin (n+1)) (i : Fin n) :
    order s i.castSucc = s.succAbove i := by
  rw [order, Equiv.trans_apply, ← Fin.succAbove_last, finSuccEquiv'_succAbove,
    finSuccEquiv'_symm_some]

theorem fixed_last {g : Perm (Fin (n+1))} (hg : g (Fin.last n) = Fin.last n) :
    ∃ p : Perm (Fin n), g = fixLast n p := by
  let e := finSuccAboveEquiv (Fin.last n)
  have he (j : Fin (n+1)) : j ≠ Fin.last n ↔ g j ≠ Fin.last n := by
    constructor
    · exact fun h e => h (g.injective (e.trans hg.symm))
    · exact fun h e => h ((congrArg g e).trans hg)
  let p := (e.trans (Equiv.subtypeEquiv g he)).trans e.symm
  refine ⟨p, ?_⟩
  apply Equiv.ext
  intro j
  induction j using Fin.lastCases with
  | last => rw [hg, fixLast_top]
  | cast i =>
    rw [fixLast_cast]
    have h₀ : e (p i) = Equiv.subtypeEquiv g he (e i) := e.apply_symm_apply _
    have h₁ : (e (p i) : Fin (n+1)) = g (e i) := congrArg Subtype.val h₀
    simpa only [e, finSuccAboveEquiv_apply, Fin.succAbove_last] using h₁.symm

theorem order_perm (g : Perm (Fin (n+1))) (s : Fin (n+1)) :
    ∃ p : Perm (Fin n), g * order s = order (g s) * fixLast n p := by
  have hh : ((order (g s))⁻¹ * (g * order s)) (Fin.last n) = Fin.last n := by
    change (order (g s)).symm (g (order s (Fin.last n))) = _
    rw [order_last, Equiv.symm_apply_eq, order_last]
  obtain ⟨p,hp⟩ := fixed_last hh
  exact ⟨p, (inv_mul_eq_iff_eq_mul.mp hp)⟩

def insertion (T : Type) [Fintype T] [DecidableEq T] (s : Fin (n+1)) :=
  onPorts T (n+1) (order s) * lastPort T n

theorem insertion_entry (s : Fin (n+1)) (x : T) (w : Words (n+1) T) (u : Words n T) :
    insertion T s (x,w) u = if x = w s ∧ w ∘ s.succAbove = u
      then ((Real.sqrt (Fintype.card T))⁻¹ : ℂ) else 0 := by
  rw [insertion, onPorts_mul, lastPort_apply]
  have hw : trim (w ∘ order s) = w ∘ s.succAbove := by
    funext i
    simp [trim]
  simp only [Function.comp_apply, order_last, hw]

theorem insertion_perm (g : Perm (Fin (n+1))) (s : Fin (n+1)) :
    ∃ p : Perm (Fin n), onPorts T (n+1) g * insertion T s =
      insertion T (g s) * wires T n p := by
  obtain ⟨p,hp⟩ := order_perm g s
  refine ⟨p, ?_⟩
  rw [insertion, insertion, ← Matrix.mul_assoc, ← map_mul, hp, map_mul, Matrix.mul_assoc,
    lastPort_map, Matrix.mul_assoc]

theorem insertion_iso [Nonempty T] (s : Fin (n+1)) :
    (insertion T s)ᴴ * insertion T s = 1 := by
  rw [insertion, conjTranspose_mul, onPorts_unitary, Matrix.mul_assoc, ← Matrix.mul_assoc
    (onPorts T (n+1) (order s)⁻¹), ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul,
    lastPort_gram]

theorem insertion_output (s : Fin (n+1)) :
    insertion T s * (insertion T s)ᴴ = J T s * (J T s)ᴴ := by
  have h : lastPort T n * (lastPort T n)ᴴ =
      J T (Fin.last n) * (J T (Fin.last n))ᴴ := by
    rw [lastPort, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rw [insertion, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (lastPort T n), h,
    Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul,
    onPorts_projector, order_last]

theorem insertion_sum :
    ∑ s : Fin (n+1), insertion T s * (insertion T s)ᴴ = Γ T (n+1) := by
  simp only [insertion_output, Γ]

end

end QuantumSwitch.Accuracy.TwoSided.Ports
