import QuantumSwitch.Stinespring.Applications.Counting.Detector
import QuantumSwitch.Stinespring.Visibility.Interference
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Distinct counting statistics of the identity channel

For the two-level detector, the no-count effect is strictly positive on
the open angle interval. Its ordinary inverse gives the survival activity.
All angles induce exactly the same ordinary channel.
-/

namespace QuantumSwitch.Counting

open QIT Matrix Real Wires
open scoped ComplexOrder MatrixOrder

noncomputable section

def pointer (α : ℝ) : PureVector (Fin 2) where
  amp i := if i = 0 then (cos α : ℂ) else (sin α : ℂ)
  trace_rankOne_eq_one := by
    simp only [Matrix.trace, Matrix.diag_apply, rankOneMatrix_apply, Fin.sum_univ_two,
      ite_true, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), Complex.star_def,
      Complex.conj_ofReal, ← sq]
    exact_mod_cast Real.cos_sq_add_sin_sq α

def apparatus (T : Type) [Fintype T] [DecidableEq T] (α : ℝ) :
    Dilation (Channel.idChannel T) (Fin 2) where
  iso := appendPure T (pointer α)
  realizes := Visibility.realizes_identity _ _

variable {T : Type} [Fintype T] [DecidableEq T] {α β : ℝ}

theorem pointer_op (T : Type) [Fintype T] [DecidableEq T] (α : ℝ) (m : Fin 2) :
    kraus (apparatus T α) m = (pointer α).amp m • (1 : CMatrix T) := by
  ext i j
  by_cases h : i = j <;> simp [kraus, apparatus, h]

theorem no_count (T : Type) [Fintype T] [DecidableEq T] (α : ℝ) :
    kraus (apparatus T α) 0 = (cos α : ℂ) • (1 : CMatrix T) := by
  rw [pointer_op]
  rfl

theorem count (ρ : State T) (α : ℝ) :
    probability (apparatus T α) ρ 1 = ((sin α ^ 2 : ℝ) : ℂ) := by
  rw [probability, record, pointer_op, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_smul, ρ.trace_eq_one]
  rw [show (pointer α).amp 1 = (sin α : ℂ) by rfl]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, sq, mul_one]

def noCountEffect (T : Type) [Fintype T] [DecidableEq T] (α : ℝ) : CMatrix T :=
  (kraus (apparatus T α) 0)ᴴ * kraus (apparatus T α) 0

theorem effect_eq (T : Type) [Fintype T] [DecidableEq T] (α : ℝ) :
    noCountEffect T α = ((cos α ^ 2 : ℝ) : ℂ) • (1 : CMatrix T) := by
  rw [noCountEffect, no_count, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, sq]

private theorem cos_positive (ha : 0 < α) (hb : α < π / 2) : 0 < cos α :=
  Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans ha,hb⟩

theorem positive (T : Type) [Fintype T] [DecidableEq T] (ha : 0 < α) (hb : α < π / 2) :
    (noCountEffect T α).PosDef := by
  rw [effect_eq]
  apply Matrix.PosDef.smul Matrix.PosDef.one
  exact_mod_cast pow_pos (cos_positive ha hb) 2

def activity (ρ : State T) (α : ℝ) := (ρ.matrix * (noCountEffect T α)⁻¹).trace - 1

theorem activity_eq (ρ : State T) (ha : 0 < α) (hb : α < π / 2) :
    activity ρ α = ((tan α ^ 2 : ℝ) : ℂ) := by
  have hc := cos_positive ha hb
  have hh : ((cos α ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hc 2).ne'
  have hi : (noCountEffect T α)⁻¹ = ((cos α ^ 2 : ℝ) : ℂ)⁻¹ • (1 : CMatrix T) := by
    apply Matrix.inv_eq_right_inv
    rw [effect_eq, Matrix.smul_mul, Matrix.one_mul, smul_inv_smul₀ hh]
  rw [activity, hi, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, ρ.trace_eq_one,
    smul_eq_mul, mul_one, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  apply congrArg Complex.ofReal
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  linarith [Real.sin_sq_add_cos_sq α]

theorem distinct_counts (ρ : State T) (ha : 0 < α) (hab : α < β) (hb : β < π / 2) :
    probability (apparatus T α) ρ 1 ≠ probability (apparatus T β) ρ 1 := by
  have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    ((neg_lt_zero.mpr Real.pi_div_two_pos).trans ha).le hb.le hab
  have ht := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  rw [count, count]
  exact Complex.ofReal_injective.ne (by nlinarith)

theorem no_identification (T : Type) [Fintype T] [DecidableEq T] :
    ¬ ∃ f : Channel T T → ℝ, ∀ α : ℝ, 0 < α → α < π / 2 →
      f (apparatus T α).iso.outputChannel = α := by
  rintro ⟨f,h⟩
  have h₁ := h (π/6) (by positivity) (by linarith [Real.pi_pos])
  have h₂ := h (π/4) (by positivity) (by linarith [Real.pi_pos])
  rw [(apparatus T (π/6)).realizes] at h₁
  rw [(apparatus T (π/4)).realizes] at h₂
  linarith [Real.pi_pos]

end

end QuantumSwitch.Counting
