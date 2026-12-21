import Accuracy.Optimal.Directional.Billing

/-!
# A common operator on the unmeasured tape

Its trace against the reduced state controls a measurement even when
both the output register and the two directions depend on the outcome.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

open Signed Double

theorem price_sub {T : Type} [Fintype T] (ρ M N : CMatrix T) :
    Signed.price ρ (M-N) = Signed.price ρ M - Signed.price ρ N := by
  rw [Signed.price,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  rfl

theorem first_price {T : Type} [Fintype T] [DecidableEq T] {ρ P : CMatrix T} {B r : ℝ}
    (hρ : 0 ≤ ρ) (ht : ρ.trace.re ≤ 1) (hp : 0 ≤ P) (hr : 0 < r)
    (hB : 0 ≤ B) (h : Signed.price ρ (Pᴴ * P) ≤ B * r^2) :
    Signed.price ρ P ≤ (B+1) * r := by
  let M := P - r • (1 : CMatrix T)
  have hx : 0 ≤ Signed.price ρ (Mᴴ * M) := by
    rw [Signed.price,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
    exact (Complex.le_def.mp (hρ.posSemidef.mul_mul_conjTranspose_same M).trace_nonneg).1
  unfold M at hx
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,star_trivial,
    Matrix.conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,
    Matrix.one_mul,hp.posSemidef.isHermitian.eq,price_sub,price_sub,price_sub,
    price_smul,price_smul,price_smul,price_one] at hx
  rw [hp.posSemidef.isHermitian.eq] at h
  apply le_of_mul_le_mul_left _ hr
  nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg r),mul_nonneg hB (sq_nonneg r)]

def budgetFactor (A b : ℝ) := 768 * (16*(A+80)/b)^4

theorem budgetFactor_nonneg (A b : ℝ) : 0 ≤ budgetFactor A b := by
  unfold budgetFactor
  positivity

def angle (k : ℕ) (L b : ℝ) := b * Real.sqrt (k / (k + L))

variable [NeZero k] {L A b : ℝ} {c d : Bit} {ρ : CMatrix (Tape k n)}

omit [NeZero k] in
theorem ratio_positive (hL : 1 ≤ L) : 0 < 1 + L / k := by
  have : 0 < L := by linarith
  positivity

theorem Moment.envelope (hm : Moment ρ A (angle k L b)) (hρ : 0 ≤ ρ)
    (ht : ρ.trace.re ≤ 1) (hL : 1 ≤ L) (hA : 1 ≤ A)
    (hb : 0 < b) (hb' : b ≤ 1/2) (h : c ≠ d) :
    ∃ P : CMatrix (Tape k n), 0 ≤ P ∧
      (∀ u : Axes k, (signedMark n u c d)ᴴ * signedMark n u c d ≤
        P ⊗ₖ (1 : CMatrix (Fin k))) ∧
      Signed.price ρ (Pᴴ * P) ≤ budgetFactor A b * (1+L/k)^2 ∧
      Signed.price ρ P ≤ (budgetFactor A b+1) * (1+L/k) := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  obtain ⟨s,hs,hn⟩ := Gaussian.vec_net (Fin k)
  rw [Fintype.card_fin] at hn
  obtain ⟨ha,ha',has,_,he⟩ := tune (zero_lt_one.trans_le hk) hL hb hb'
  let P := (16:ℝ) • CFC.sqrt (budget hs n c d (angle k L b) (A+80))
  have hp : 0 ≤ P := smul_nonneg (by norm_num) (CFC.sqrt_nonneg _)
  have h2 : Signed.price ρ (Pᴴ*P) ≤ budgetFactor A b * (1+L/k)^2 := by
    refine (Moment.second hs hn ht hm hA h ha.le ha' has).trans_eq ?_
    unfold angle
    rw [he,add_div,div_self (Nat.cast_ne_zero.mpr (NeZero.ne k)),budgetFactor,mul_assoc 768]
  exact ⟨P,hp,common_bound hs n hk h ha has (by linarith),h2,
    first_price hρ ht hp (ratio_positive hL) (budgetFactor_nonneg _ _) h2⟩

end QuantumSwitch.Accuracy.Optimal.Directional
