import Accuracy.Allocation.Test.Read

/-! # Scalar estimates for finite families of marked experiments -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] {X : Type} [Fintype X] [DecidableEq X]

theorem mass_ket (x : X) : mass (ket x) = 1 := ket_mass x

omit [DecidableEq X] in
theorem ket_sum (P : Ket X) : mass P = ∑ x, ‖P x ()‖^2 := by
  rw [mass_abs,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]

theorem no_ref (B : CMatrix X) (hb : ‖B‖ ≤ 1) :
    ‖B.submatrix id (Prod.snd : Unit × X → X)‖ ≤ 1 :=
  (TwoSided.Auxiliary.norm_submatrix_le _ Function.injective_id
    (fun ⟨⟨⟩,_⟩ ⟨⟨⟩,_⟩ h => Prod.ext rfl h)).trans hb

omit [DecidableEq X] in
theorem no_ref_eval (B : CMatrix X) (V : Ket X) :
    B.submatrix id (Prod.snd : Unit × X → X) * col V = B * V := by
  ext i ⟨⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type,col]

theorem avg_le [Nonempty I] {x : I → ℝ} {r : ℝ} (hx : ∀ i, x i ≤ r) :
    (∑ i, x i) / Fintype.card I ≤ r := by
  rw [div_le_iff₀ (by positivity)]
  exact (sum_le_sum (s := univ) fun i _ => hx i).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm])

theorem avg_sq [Nonempty I] {x : I → ℝ} {r : ℝ} (hx : ∀ i, x i ≤ r) :
    ∑ i, ‖bellScale I‖^2 * x i ≤ r := by
  rw [← mul_sum,bell_norm,← div_eq_inv_mul]
  exact avg_le hx

theorem sq_pair (x y : ℂ) : ‖x + y‖^2 ≤ 2 * ‖x‖^2 + 2 * ‖y‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem sq_diff (x y : ℂ) : ‖x - y‖^2 ≤ 2 * ‖x‖^2 + 2 * ‖y‖^2 := by
  simpa [sub_eq_add_neg] using sq_pair x (-y)

theorem sq_mix {u v x : ℂ} (h : x = u + v) : ‖x‖^2 ≤ 2 * ‖u‖^2 + 2 * ‖v‖^2 :=
  h.symm ▸ sq_pair u v

end QuantumSwitch.Accuracy.Allocation.Test
