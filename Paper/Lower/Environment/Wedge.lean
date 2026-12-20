import Paper.Lower.Environment.Anti
import Paper.Lower.Environment.Sequential
import Paper.Lower.Environment.Symmetry

/-!
# Normalized alternating tensors from successive creation operators
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open Equiv Young

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]

def vacuum (R : Type) [DecidableEq R] : Finset R → ℂ :=
  fun S => if S = ∅ then 1 else 0

@[simp] theorem vacuum_weight (R : Type) [Fintype R] [DecidableEq R] :
    weight (vacuum R) = 1 := by
  simp [weight, vacuum, apply_ite, ite_pow]

def rootFactor (m : ℕ) : ℂ := (Real.sqrt ((m+1 : ℕ) : ℝ) : ℂ)⁻¹

theorem root_norm (m : ℕ) : ‖rootFactor m‖ ^ 2 = ((m+1 : ℕ) : ℝ)⁻¹ := by
  rw [rootFactor, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity)]

def wedgeStep (m : ℕ) (i : R) := rootFactor m • creation R i

def wedge (R : Type) [Fintype R] [DecidableEq R] (m : ℕ) :=
  sequential (vacuum R) wedgeStep m

def column (x : Words m R) (S : Finset R) : ℂ := wedge R m S x

theorem column_zero (x : Words 0 R) : column x = vacuum R := rfl

theorem column_next (x : Words (m+1) R) :
    column x = rootFactor m •
      (creation R (x (Fin.last m)) *ᵥ column (x ∘ Fin.castSucc)) := by
  funext S
  simp only [column, wedge, sequential, appendStep, Matrix.of_apply, wedgeStep,
    Matrix.smul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

omit [Fintype R] [DecidableEq R] in
theorem swap_init (x : Words (m+1) R) (i j : Fin m) :
    (x ∘ swap i.castSucc j.castSucc) ∘ Fin.castSucc =
      (x ∘ Fin.castSucc) ∘ swap i j := by
  funext t
  by_cases hi : t = i
  · simp [hi]
  by_cases hj : t = j
  · simp [hj]
  have h₁ : t.castSucc ≠ i.castSucc := fun h => hi (Fin.castSucc_injective _ h)
  have h₂ : t.castSucc ≠ j.castSucc := fun h => hj (Fin.castSucc_injective _ h)
  simp [swap_apply_of_ne_of_ne hi hj, swap_apply_of_ne_of_ne h₁ h₂]

theorem column_last (x : Words (m+2) R) :
    column (x ∘ swap (Fin.last m).castSucc (Fin.last (m+1))) = -column x := by
  let i := (Fin.last m).castSucc
  let j := Fin.last (m+1)
  have he : ((x ∘ swap i j) ∘ Fin.castSucc) ∘ Fin.castSucc =
      (x ∘ Fin.castSucc) ∘ Fin.castSucc := by
    funext t
    have h₁ : t.castSucc.castSucc ≠ i :=
      fun h => t.castSucc_lt_last.ne (Fin.castSucc_injective _ h)
    have h₂ : t.castSucc.castSucc ≠ j := t.castSucc.castSucc_lt_last.ne
    simp [swap_apply_of_ne_of_ne h₁ h₂]
  change column (x ∘ swap i j) = _
  rw [column_next, column_next, column_next x, column_next (x ∘ Fin.castSucc), he]
  simp only [Function.comp_apply, show (Fin.last m).castSucc = i from rfl,
    show Fin.last (m+1) = j from rfl, swap_apply_left, swap_apply_right,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  rw [creation_anti, Matrix.neg_mulVec, smul_neg, smul_neg]

theorem column_adjacent (x : Words m R) (i j : Fin m) (hij : i.val + 1 = j.val) :
    column (x ∘ swap i j) = -column x := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    by_cases hj : j = Fin.last m
    · subst j
      cases m with
      | zero => omega
      | succ n =>
        have hi : i = (Fin.last n).castSucc := by
          apply Fin.ext
          simp at hij ⊢
          omega
        rw [hi]
        exact column_last x
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last (show i ≠ Fin.last m by
      intro hi
      simp [hi] at hij
      omega)
    rw [column_next, column_next x, swap_init,
      ih (x ∘ Fin.castSucc) i j hij, Function.comp_apply,
      swap_apply_of_ne_of_ne i.castSucc_lt_last.ne' j.castSucc_lt_last.ne', Matrix.mulVec_neg,
      smul_neg]

theorem alternating (u : Finset R → ℂ) :
    SymmetricOn (wires R m) (-1) Finset.univ ((wedge R m)ᴴ *ᵥ u) := by
  have he : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => i.isLt)
  rw [← he]
  apply of_adjacent_symmetry (by norm_num)
  intro i j hij _
  funext x
  rw [Young.S, wires_mul, Pi.smul_apply, neg_one_smul]
  change (∑ S, star (column (x ∘ swap i j) S) * u S) =
    -(∑ S, star (column x S) * u S)
  simp [column_adjacent x i j hij, Finset.sum_neg_distrib]

end

end QuantumSwitch.Paper.Lower.Environment
