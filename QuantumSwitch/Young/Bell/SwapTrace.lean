import QuantumSwitch.Young.Bell.Last

/-! # The partial trace of a swap in the Bell normalization -/

open Equiv Matrix QIT
noncomputable section
namespace QuantumSwitch.Young.Bell

variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]

omit [Fintype T] [DecidableEq T] in
theorem exchange_symm (r s : Fin n) (v : Rest T r) :
    (exchange T s r).symm v = exchange T r s v := by
  ext j
  change v ((swapVacancy s r).symm j) = v (swapVacancy r s j)
  apply congrArg v
  apply Subtype.ext
  change swap s r j = swap r s j
  rw [swap_comm]

theorem J_swap {r s : Fin n} (hrs : r ≠ s) :
    (J T r)ᴴ * S (onPorts T n) s r * J T r = (Fintype.card T : ℂ)⁻¹ • (1 : CMatrix _) := by
  rw [Matrix.mul_assoc]
  ext u v
  rw [Matrix.mul_apply]
  simp_rw [swap_J,exchange_symm]
  change ((J T r)ᴴ * J T s) u (exchange T r s v) = _
  simp [J_offdiag hrs,Matrix.one_apply]

theorem lastPort_swap (i : Fin n) :
    (lastPort T n)ᴴ * S (onPorts T (n+1)) i.castSucc (Fin.last n) * lastPort T n =
      (Fintype.card T : ℂ)⁻¹ • (1 : CMatrix _) := by
  ext u v
  have he := congrArg (fun A => A ((remaining T n).symm u) ((remaining T n).symm v))
    (J_swap (T := T) i.castSucc_lt_last.ne')
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    (remaining T n).symm.apply_eq_iff_eq] at he
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  exact he

end QuantumSwitch.Young.Bell
