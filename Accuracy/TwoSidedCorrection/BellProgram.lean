import Accuracy.TwoSidedCorrection.CoherentAverage
import Accuracy.TwoSidedCorrection.CompressedVariance
import Accuracy.TwoSidedCorrection.Wires
import QuantumSwitch.Young.Bell.Basic

/-!
# The Choi contraction and the Bell Gram operator

The full output of the isometry, including the untouched purifying system,
is retained in this calculation. The Bell projection acts only on the input
halves, so its large-eigenvalue cutoff can be imposed on those halves alone.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Finset Young.Bell
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ} {α β σ : Type} [Fintype α] [Fintype β] [Fintype σ]
  [DecidableEq α] [DecidableEq β] [DecidableEq σ] [Nonempty α]

abbrev C (n : ℕ) (α β σ : Type) [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq σ] :=
  average (Fin n) (bell α β σ)

def separate (n : ℕ) (α β σ : Type) :
    ((α × σ) × (Fin n → α × β)) ≃ ((α × Words n α) × (σ × Words n β)) where
  toFun p := ((p.1.1, fun j => (p.2 j).1), (p.1.2, fun j => (p.2 j).2))
  invFun p := ((p.1.1,p.2.1), fun j => (p.1.2 j, p.2.2 j))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α] in
theorem split_others (i : Fin n) (u v : Fin n → α × β) :
    others i u = others i v ∧ (u i).2 = (v i).2 ↔
      restrict α i (fun j => (u j).1) = restrict α i (fun j => (v j).1) ∧
      (fun j => (u j).2) = fun j => (v j).2 := by
  constructor
  · rintro ⟨h,e⟩
    constructor
    · exact funext fun j => congrArg Prod.fst (congrFun h j)
    · funext j
      by_cases h' : j = i
      · exact h' ▸ e
      · exact congrArg Prod.snd (congrFun h ⟨j,h'⟩)
  · rintro ⟨h,e⟩
    exact ⟨funext fun j => Prod.ext (congrFun h j) (congrFun e j), congrFun e i⟩

omit [Nonempty α] in
theorem C_compression (H : Matrix (β × σ) (β × σ) ℂ) :
    (C n α β σ)ᴴ *
        ((1 : Matrix (Residual (Fin n) (α × β)) (Residual (Fin n) (α × β)) ℂ) ⊗ₖ H) *
        C n α β σ = raw (Fin n) α H :=
  average_compression _ _

omit [Fintype σ] [Fintype β] [DecidableEq σ] [DecidableEq β] in
theorem bell_component (i : Fin n) (x y : α) (u v : Words n α) :
    ((Fintype.card α : ℂ) ^ 2 • (J α i * (J α i)ᴴ)) (x,u) (y,v) =
      if x = u i ∧ y = v i ∧ restrict α i u = restrict α i v then (Fintype.card α : ℂ)
      else 0 := by

  have hs : (Real.sqrt (Fintype.card α) : ℂ) ^ 2 = (Fintype.card α : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
  have hc : (Fintype.card α : ℂ) ^ 2 *
      ((Real.sqrt (Fintype.card α) : ℂ)⁻¹ * (Real.sqrt (Fintype.card α) : ℂ)⁻¹) =
      (Fintype.card α : ℂ) := by
    rw [← pow_two, inv_pow, hs, sq, mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), mul_one]
  by_cases hx : x = u i <;> by_cases hy : y = v i <;>
    simp [Matrix.mul_apply, apply_ite (starRingEnd ℂ), ite_mul, mul_ite, hx, hy, hc]

theorem local_component (i : Fin n) :
    let e := separate n α β σ
    let B := (Fintype.card α : ℂ) ^ 2 • (J α i * (J α i)ᴴ)
    localAction i ((bell α β σ)ᴴ * bell α β σ) =
      (B ⊗ₖ (1 : Matrix (σ × Words n β) (σ × Words n β) ℂ)).submatrix e e := by
  intro e B
  have hs : (Real.sqrt (Fintype.card α) : ℂ) ^ 2 = (Fintype.card α : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
  ext ⟨⟨x,s⟩,u⟩ ⟨⟨y,t⟩,v⟩
  have h := split_others i u v
  simp only [Matrix.submatrix_apply, e, separate, Equiv.coe_fn_mk, kroneckerMap_apply, B,
    bell_component, Matrix.one_apply, Prod.mk.injEq, localAction, Matrix.of_apply, ← others_iff]
  simp [Matrix.mul_apply, bell, Fintype.sum_prod_type, ite_and, apply_ite (starRingEnd ℂ),
    ite_mul, mul_ite, sum_ite_irrel, ← pow_two, hs]
  split_ifs <;> grind

/-- Equation (97) as a single matrix identity on all the registers. -/
theorem C_gram :
    let e := separate n α β σ
    (C n α β σ)ᴴ * C n α β σ =
      ((n : ℂ)⁻¹ * (Fintype.card α : ℂ) ^ 2) •
        ((Γ α n ⊗ₖ (1 : Matrix (σ × Words n β) (σ × Words n β) ℂ)).submatrix e e) := by
  intro e
  rw [C, average_gram, programMean, Fintype.card_fin, mul_smul, Γ]
  simp only [local_component]
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply, kroneckerMap_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rfl

end

end QuantumSwitch.Accuracy.TwoSided.Program
