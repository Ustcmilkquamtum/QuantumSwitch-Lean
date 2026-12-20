import Accuracy.TwoSidedCorrection.LocalMoments
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Coherently averaging one-register contractions

The auxiliary label remembers both the selected program and all untouched
registers. Orthogonality of these labels gives (97), including the factor
1/n, for rectangular local maps.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Finset
open scoped Kronecker

noncomputable section

variable {ι α β γ : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ]

abbrev Residual (ι β : Type*) := Σ i : ι, {j : ι // j ≠ i} → β

def others (i : ι) (u : ι → β) : {j : ι // j ≠ i} → β := fun j => u j

omit [Fintype ι] [Fintype β] [DecidableEq β] in
theorem others_iff (i : ι) (u v : ι → β) :
    others i u = others i v ↔ Function.update u i (v i) = v := by
  constructor
  · intro h
    funext j
    by_cases e : j = i
    · simp [e]
    · rw [Function.update_of_ne e]
      exact congrFun h ⟨j,e⟩
  · intro h
    funext j
    have h₀ := congrFun h (j : ι)
    rwa [Function.update_of_ne j.property] at h₀

def stack (ι : Type*) [Fintype ι] [DecidableEq ι] (T : Matrix γ (α × β) ℂ) :
    Matrix (Residual ι β × γ) (α × (ι → β)) ℂ :=
  Matrix.of fun x y => if others x.1.1 y.2 = x.1.2 then T x.2 (y.1, y.2 x.1.1) else 0

def average (ι : Type*) [Fintype ι] [DecidableEq ι] (T : Matrix γ (α × β) ℂ) :=
  (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ • stack ι T

omit [Fintype α] [DecidableEq α] [DecidableEq γ] in
theorem stack_lift (H : Matrix γ γ ℂ) (T : Matrix γ (α × β) ℂ) :
    ((1 : Matrix (Residual ι β) (Residual ι β) ℂ) ⊗ₖ H) * stack ι T =
      stack ι (H * T) := by
  ext ⟨⟨i,u⟩,x⟩ ⟨y,v⟩
  simp [Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, sum_ite_irrel]
  simp [stack, mul_ite, sum_ite_irrel, Matrix.mul_apply]

omit [Fintype α] [DecidableEq α] [DecidableEq γ] in
theorem stack_gram (T U : Matrix γ (α × β) ℂ) :
    (stack ι T)ᴴ * stack ι U = ∑ i, localAction i (Tᴴ * U) := by
  ext ⟨x,u⟩ ⟨y,v⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma, Matrix.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  simp [Matrix.mul_apply, stack, localAction, apply_ite (starRingEnd ℂ), ite_mul,
    mul_ite, sum_ite_irrel, ← others_iff]

omit [Fintype α] [DecidableEq α] [DecidableEq γ] in
theorem average_compression (H : Matrix γ γ ℂ) (T : Matrix γ (α × β) ℂ) :
    (average ι T)ᴴ * ((1 : Matrix (Residual ι β) (Residual ι β) ℂ) ⊗ₖ H) * average ι T =
      programMean (fun i => localAction i (Tᴴ * H * T)) := by
  have hs : (Real.sqrt (Fintype.card ι) : ℂ) ^ 2 = (Fintype.card ι : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  simp only [average, conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, stack_lift, stack_gram,
    ← pow_two, inv_pow, hs, programMean]

omit [Fintype α] [DecidableEq α] [DecidableEq γ] in
theorem average_gram (T : Matrix γ (α × β) ℂ) :
    (average ι T)ᴴ * average ι T = programMean (fun i => localAction i (Tᴴ * T)) := by
  classical
  simpa using average_compression (ι := ι) (1 : Matrix γ γ ℂ) T

end

end QuantumSwitch.Accuracy.TwoSided.Program
