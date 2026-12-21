import Accuracy.Optimal.Precision.Program.Totals
import Accuracy.Optimal.Precision.SlotScale
import Accuracy.Optimal.Precision.Radius
import Accuracy.Optimal.Precision.ProgramPrice

/-! # Price of the projected early U terms in the full precision estimate -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

theorem tail (h : SlotScale q k) (hr : k ≤ R) :
    (q:ℝ) * Real.exp (-(R:ℝ)) ≤ 2*load q k := by
  have hk := Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg _) 2
  norm_num [Nat.factorial] at hk
  have hh : (k:ℝ)^2 ≤ 2*Real.exp R := by
    linarith [Real.exp_le_exp.mpr (show (k:ℝ) ≤ R by exact_mod_cast hr)]
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),h.amount]
  convert mul_le_mul_of_nonneg_right hh h.pos_load.le using 1
  ring

def constant (K : ℕ) (c B H : ℝ) : ℝ :=
  max 1 (‖fee K B‖^2 * (112 / (1/13) * (4/c + 1))^2 * (H+2))

theorem price [NeZero k] {b H : ℝ} (h : SlotScale q k) (hr : k ≤ R)
    (hR : (R:ℝ) ≤ (4/b+1)*(k*load q k)) (hH : 1 ≤ H) (B : ℝ) :
    (k:ℝ)⁻¹^2 * (‖fee K B‖^2 *
      (priceRow R * (H*load q k + q * Real.exp (-(R:ℝ))))) ≤
      constant K b B H * load q k^3 := by
  have hq : H*load q k + q * Real.exp (-(R:ℝ)) ≤ (H+2)*load q k := by
    rw [add_mul]
    exact add_le_add le_rfl (tail h hr)
  have hp : priceRow R ≤ (112 / (1/13) * ((4/b+1)*(k*load q k)))^2 :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hR (by norm_num)) _
  have hL := h.pos_load
  have hK := h.pos
  have hs := mul_le_mul hp hq (by positivity) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (sq_nonneg ‖fee K B‖)) (sq_nonneg (k:ℝ)⁻¹)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (le_max_right (1:ℝ) (‖fee K B‖^2 * (112 / (1/13) * (4/b + 1))^2 * (H+2)))
    (pow_nonneg hL.le 3))
  field_simp

end Program

open World

theorem Setting.program_integrable [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (p : Trial K) (c e : Bit) (hc : c ≠ e) :
    Integrable (fun w => weight (∑ s, S.firstClipped C a (frames w) c e
      (S.state C a (frames w) p) s)) (World.law k K) := by
  simp_rw [fun F => Program.last_sum S C a F p c e hc]
  exact ((integrable_finsetSum _ fun s _ =>
    Program.marked_int S C a p s c e).const_mul _).const_mul _

theorem program_price {K : ℕ} [NeZero K] {c B : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2)
    (_hB : 1 ≤ B) : ProgramPrice K c B := by
  intro H hH
  refine ⟨Program.constant K c B H,le_max_left _ _,2,?_⟩
  intro k q _ hk hl S _ hb _ C a ho p i j hij
  refine (Program.total S C a p i j ho hij).trans ?_
  rw [hb]
  exact Program.price ⟨hk,hl⟩ (radius_ge hc hc' hl) (radius_le hc hl) hH B

end QuantumSwitch.Accuracy.Optimal.Precision
