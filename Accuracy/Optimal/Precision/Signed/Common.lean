import Accuracy.Optimal.Precision.Signed.Moments
import Accuracy.Optimal.Precision.Signed.Bill

/-! # One price for all directions, outcomes, and frame choices -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

def amount (A : ℝ) := 4 * (768 * (16*(A+80)/(1/2))^4)

def AllStates (P : CMatrix (Tape k q)) (A : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (f : Tape k q × X → ℂ), weight f ≤ 1 →
    (∀ J : Finset (Fin q), SignedMoment (density (Parity.color J f)) A (timed q k)) →
    weight ((P ⊗ₖ (1 : CMatrix X)) *ᵥ f) ≤ amount A * (((k:ℝ) + load q k) / k)^2

theorem common [NeZero k] {A : ℝ} (hA : 1 ≤ A) (hl : 1 ≤ load q k)
    {i j : Bit} (h : i ≠ j) (I : Finset (Fin q)) :
    ∃ P : CMatrix (Tape k q), 0 ≤ P ∧
      (∀ (x : Fin k) (v : Fin k → ℂ), weight v = 1 →
        (cutMark I i j x v)ᴴ * cutMark I i j x v ≤ P ⊗ₖ (1 : CMatrix (Fin k))) ∧
      AllStates P A := by
  obtain ⟨s,hs,hn⟩ := Gaussian.vec_net (Fin k)
  rw [Fintype.card_fin] at hn
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  obtain ⟨ht,ht',hts,hlt,he⟩ := Signed.tune (zero_lt_one.trans_le hk) hl
    (by norm_num : (0:ℝ) < 1/2) le_rfl
  let Q := (16:ℝ) • CFC.sqrt (Signed.budget hs q i j (timed q k) (A+80))
  have hp : 0 ≤ Q := smul_nonneg (by norm_num) (CFC.sqrt_nonneg _)
  refine ⟨priceOn Q I,price_nonneg hp _,dominate h
    (Signed.common_bound hs q hk h ht hts (by linarith : 1 ≤ A+80)) I,?_⟩
  intro X _ _ f hf hm
  rw [amount,mul_assoc 4]
  apply bill_price
  intro J
  have hρ : (density (Parity.color J f)).trace.re ≤ 1 := by rw [density_weight,Parity.color_weight]; exact hf
  have hb := Signed.common_price hs hn hρ (hm J) hA h ht.le ht' hlt hts
    (σ := fun _ : Unit => density (Parity.color J f)) (by simp)
  simpa only [Fintype.sum_unique,Q,timed,he,mul_assoc] using hb


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
