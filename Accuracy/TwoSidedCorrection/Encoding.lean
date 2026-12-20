import Accuracy.TwoSidedCorrection.OrderedPort
import Accuracy.TwoSidedCorrection.ProductRegisters

/-!
# The sender map and the receiver encoding in (82) and (84)

We represent a resource by its coefficient matrix w = O_w / √(d^m).
The same convention for z absorbs the Bell-state normalizations in
the coefficient √d / √m of the sender map.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Equiv Young Young.Bell Finset
open scoped Kronecker

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

abbrev Label (n : ℕ) (T : Type) := Fin (n+1) × Words n T

def portScale (n : ℕ) : ℂ := (Real.sqrt (n+1) : ℂ)⁻¹

def senderScale (T : Type) [Fintype T] (n : ℕ) : ℂ :=
  (Real.sqrt (Fintype.card T) : ℂ) * portScale n

def encoding (z : Matrix (Words n T) (Words n T) ℂ) :
    Matrix (Label n T × Words (n+1) T) T ℂ :=
  Matrix.of fun p x =>
    if x = p.2 p.1.1 then portScale n * z p.1.2 (p.2 ∘ p.1.1.succAbove) else 0

def pack (A : Fin (n+1) → Matrix (Words n T) (T × Words (n+1) T) ℂ) :
    Matrix (Label n T) (T × Words (n+1) T) ℂ :=
  Matrix.of fun p q => A p.1 p.2 q

def senderMap (p : Matrix (Words (n+1) T) (Words (n+1) T) ℂ)
    (z : Matrix (Words n T) (Words n T) ℂ) :=
  senderScale T n • pack fun s =>
    z * (insertion T s)ᴴ * ((1 : Matrix T T ℂ) ⊗ₖ p)

omit [DecidableEq T] in
theorem pack_gram (A : Fin (n+1) → Matrix (Words n T) (T × Words (n+1) T) ℂ) :
    (pack A)ᴴ * pack A = ∑ s, (A s)ᴴ * A s := by
  ext x y
  simp only [pack, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]

omit [DecidableEq T] in
theorem senderScale_sq : star (senderScale T n) * senderScale T n =
    (Fintype.card T : ℂ) / (n + 1) := by
  have h₁ : (Real.sqrt (Fintype.card T) : ℂ) ^ 2 = (Fintype.card T : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card T))
  have h₂ : (Real.sqrt (n+1) : ℂ) ^ 2 = (n + 1 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  simp only [senderScale, portScale, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← pow_two, mul_pow, inv_pow, h₁, h₂, div_eq_mul_inv]

theorem sender_gram (p : Matrix (Words (n+1) T) (Words (n+1) T) ℂ)
    (z : Matrix (Words n T) (Words n T) ℂ) :
    let P := (1 : Matrix T T ℂ) ⊗ₖ p
    (senderMap p z)ᴴ * senderMap p z =
      ((Fintype.card T : ℂ) / (n + 1)) •
        (Pᴴ * (∑ s : Fin (n+1), insertion T s * (zᴴ * z) * (insertion T s)ᴴ) * P) := by
  intro P
  rw [senderMap, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    senderScale_sq, pack_gram, Matrix.mul_sum, Matrix.sum_mul]
  exact congrArg _ (sum_congr rfl fun s _ => by
    simp only [P, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc])

theorem encoding_gram (z : Matrix (Words n T) (Words n T) ℂ) :
    (encoding z)ᴴ * encoding z = (zᴴ * z).trace • (1 : Matrix T T ℂ) := by
  let Z (s : Fin (n+1)) (x y : T) :=
    ∑ u : Words n T, ∑ w : Words (n+1) T,
      star (encoding z ((s,u),w) x) * encoding z ((s,u),w) y
  have hz (s : Fin (n+1)) (x y : T) : Z s x y =
      (star (portScale n) * portScale n) * (zᴴ * z).trace *
        (1 : Matrix T T ℂ) x y := by
    unfold Z
    rw [Matrix.trace_mul_comm, Matrix.trace, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun u _ => ?_
    let e : Words (n+1) T ≃ T × Words n T :=
      (Equiv.funSplitAt s T).trans
        ((Equiv.refl T).prodCongr ((finSuccAboveEquiv s).symm.arrowCongr (Equiv.refl T)))
    let f (b : T × Words n T) :=
      star (if x = b.1 then portScale n * z u b.2 else 0) *
        (if y = b.1 then portScale n * z u b.2 else 0)
    change (∑ w : Words (n+1) T, f (e w)) = _
    rw [e.sum_comp, Fintype.sum_prod_type]
    by_cases h : x = y
    · subst y
      simp [f, Matrix.mul_apply, apply_ite (starRingEnd ℂ),
        ite_mul, mul_ite, sum_ite_irrel, Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [f, apply_ite (starRingEnd ℂ), ite_mul, mul_ite,
        sum_ite_irrel, h]
  have hs : star (portScale n) * portScale n = (n + 1 : ℂ)⁻¹ := by
    have h₂ : (Real.sqrt (n+1) : ℂ) ^ 2 = (n + 1 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
    simp only [portScale, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← pow_two, inv_pow, h₂]
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  change (∑ s, Z s x y) = _
  simp only [hz, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, Matrix.smul_apply, smul_eq_mul]

end

end QuantumSwitch.Accuracy.TwoSided.Ports
