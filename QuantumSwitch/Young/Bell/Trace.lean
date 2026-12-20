import QuantumSwitch.Young.Bell.Partial

/-! # Tracing the Bell compression of an operator -/

open Matrix Equiv QIT Finset
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Young.Bell

variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]

def splitEnd (T : Type) (n : ℕ) : Words (n+1) T ≃ T × Words n T :=
  (Equiv.funSplitAt (Fin.last n) T).trans (Equiv.prodCongr (Equiv.refl _) (remaining T n))

omit [Fintype T] [DecidableEq T] in
theorem splitEnd_apply (y : Words (n+1) T) : splitEnd T n y = (y (Fin.last n), trim y) :=
  Prod.ext rfl (remaining_restrict y)

theorem lastPort_snoc (a : T) (y : Words (n+1) T) (w : Words n T) :
    lastPort T n (a,y) w = if y = (splitEnd T n).symm (a,w)
      then (Real.sqrt (Fintype.card T) : ℂ)⁻¹ else 0 := by
  simp [lastPort_apply, (splitEnd T n).eq_symm_apply, splitEnd_apply, eq_comm (a := a)]

theorem mul_lastPort (B : CMatrix (Words (n+1) T)) (a : T) (y : Words (n+1) T) (w : Words n T) :
    (((1 : CMatrix T) ⊗ₖ B) * lastPort T n) (a,y) w =
      B y ((splitEnd T n).symm (a,w)) * (Real.sqrt (Fintype.card T) : ℂ)⁻¹ := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [Matrix.one_apply,lastPort_snoc,ite_mul,mul_ite]

theorem lastPort_diag [Nonempty T] (B : CMatrix (Words (n+1) T)) (w : Words n T) :
    (Fintype.card T : ℂ) * ((lastPort T n)ᴴ * ((1 : CMatrix T) ⊗ₖ B) * lastPort T n) w w =
      ∑ a : T, B ((splitEnd T n).symm (a,w)) ((splitEnd T n).symm (a,w)) := by
  have hs : (Real.sqrt (Fintype.card T) : ℂ) ^ 2 = (Fintype.card T : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card T))
  have hd : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp [lastPort_snoc,mul_lastPort,apply_ite star,ite_mul]
  rw [mul_left_comm (_ : ℂ)⁻¹, ← pow_two, inv_pow,hs,mul_left_comm, mul_inv_cancel₀ hd,mul_one]

theorem lastPort_trace [Nonempty T] (B : CMatrix (Words (n+1) T)) :
    (Fintype.card T : ℂ) *
      ((lastPort T n)ᴴ * ((1 : CMatrix T) ⊗ₖ B) * lastPort T n).trace = B.trace := by
  rw [Matrix.trace,Matrix.trace,Finset.mul_sum,← (splitEnd T n).symm.sum_comp,
    Fintype.sum_prod_type,Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact sum_congr rfl (fun i _ => lastPort_diag B i)

variable [Nonempty T]

theorem block_trace (ν : YoungDiagram) (p : (Fin n → ℤ) → Prop) :
    ((contraction T n).block ν * cut (wires_unitary T n) p).trace =
      (schur T (n+1) ν * cut (wires_unitary T (n+1)).subgroup p).trace := by
  have he := cut_natural (wires_unitary T n) (onPorts_unitary T (n+1)).subgroup
    (lastPort T n) (lift_X _ (fun i j => lastPort_map (swap i j))) p
  rw [amplify_cut (wires_unitary T (n+1)).subgroup _ (fun _ => rfl)] at he
  rw [contraction_eq,Matrix.smul_mul,Matrix.mul_assoc _ (lastPort T n),← he,
    ← Matrix.mul_assoc, Matrix.mul_assoc (lastPort T n)ᴴ,← mul_kronecker_mul,Matrix.one_mul,
    trace_smul,smul_eq_mul,lastPort_trace]

end QuantumSwitch.Young.Bell
