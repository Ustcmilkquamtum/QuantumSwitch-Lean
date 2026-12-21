import Accuracy.Optimal.Moments.ProbeBounds
import Accuracy.Optimal.Moments.Arrays

/-! # Changing the normalization when a scalar index crosses groups -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {G : CMatrix (Data k)}

theorem portion_le [NeZero k] (B : CMatrix (Data k)) (c e : Bit) :
    ‖portion B c e‖ ≤ ‖B‖ := by
  unfold portion
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [inc_norm,mul_one]
  exact (Matrix.l2_opNorm_mul _ _).trans_eq
    (by rw [Matrix.l2_opNorm_conjTranspose,inc_norm,one_mul])

theorem Near.block_size [NeZero k] (h : Near ℓ G) (hl : 1 ≤ ℓ) (c e : Bit) :
    ‖portion G c e‖ ≤ 4 := by
  refine (portion_le G c e).trans ?_
  have hc := h.close hl
  have hh : 3/ℓ ≤ 3 := div_le_self (by norm_num) hl
  have ht := norm_add_le (G-1) 1
  rw [sub_add_cancel,norm_one] at ht
  linarith

theorem Near.cross_size [NeZero k] (h : Near ℓ G) (hl : 1 ≤ ℓ) {c e : Bit} (hne : c ≠ e) :
    ‖portion G c e‖ ≤ 3/ℓ := by
  have he : portion G c e = portion (G-1) c e := by
    ext i j
    simp [portion_entry,hne]
  rw [he]
  exact (portion_le _ _ _).trans (h.close hl)

theorem Near.price_change [NeZero k] {J : CMatrix (Data k)}
    (hJ : Near ℓ J) (hG : Near ℓ G) (hl : 1 ≤ ℓ) (a b c e : Bit) :
    ‖portion J c a‖ * ‖portion G b e‖ * price k ℓ c e ≤ 16 * price k ℓ a b := by
  have hp : 0 < ℓ := by linarith
  have ha := hJ.block_size hl c a
  have hb := hG.block_size hl b e
  by_cases h : den ℓ c e ≤ den ℓ a b
  · exact (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)) (price_nonneg k hp c e)
        (by norm_num)).trans_eq (by unfold price; ring)
  have h₀ : c = e := by
    by_contra hh
    simp only [den,hh,↓reduceIte] at h
    split at h <;> nlinarith
  subst e
  have h₁ : a ≠ b := by intro he; simp [den,he] at h
  have ht : ‖portion J c a‖ * ‖portion G b c‖ ≤ 4 * (3/ℓ) := by
    by_cases hh : b = c
    · subst c
      rw [mul_comm]
      exact mul_le_mul hb (hJ.cross_size hl (Ne.symm h₁)) (norm_nonneg _) (by norm_num)
    exact mul_le_mul ha (hG.cross_size hl hh) (norm_nonneg _) (by norm_num)
  refine (mul_le_mul_of_nonneg_right ht (price_nonneg k hp c c)).trans ?_
  simp only [price,den,h₁,↓reduceIte]
  field_simp
  nlinarith

end QuantumSwitch.Accuracy.Optimal.Moments
