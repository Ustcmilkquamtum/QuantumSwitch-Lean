import Accuracy.Optimal.Moments.MainCost
import Accuracy.Optimal.Moments.NetCost

/-! # Full outcome-dependent column inequality -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

def allCost (A B : ℝ) := 4*(baseCost A B + 6*coverPrice A + 4*readRate A^2)

theorem allCost_pos (ha : 1 ≤ A) (hb : 0 ≤ B) : 0 < allCost A B := by
  have hp := coverPrice_pos ha
  have hc := zero_lt_one.trans_le (cutoff_ge ha)
  unfold allCost baseCost; positivity

variable {R : CMatrix (Tape k q)} {s : Finset (Vec (Fin k))}

def totalBill (ξ : Packed L k q X) (A B : ℝ) (p : Panel k (width A (load q k)))
    (c e : Bit) (m : ℕ) (R : CMatrix (Tape k q)) (s : Finset (Vec (Fin k))) (x : Sample k) :=
  4*(mainBill ξ A B p x + discardedBill (leftover R ξ) A p m x +
    4*((∑ t ∈ s, bundleMass c e (reflect t) (m+1) ξ x) / (cutoff A * (q:ℝ)^2)^m))

namespace Chain.Choice
variable {P : Chain k q} (K : P.Choice)

theorem pay_all (h : Interpolates R B) (ha : 1 ≤ A) (hb : 0 ≤ B) (hR : Rᴴ = R)
    (hR' : R*R = R) (hq : 1 ≤ (q:ℝ)) (hl : 1 ≤ load q k) (ho : OrderBudget A k m)
    (hne : c ≠ e) (hs : TestNet s) (ξ : Packed L k q P.Last)
    (p : Panel k (width A (load q k))) (x : Sample k) :
    K.pricedColumn c e (outcome c e false x) (observed ξ x) ≤
      totalBill ξ A B p c e m R s x := by
  have hg := zero_le_one.trans (guard_ge ha)
  have ht := zero_le_one.trans (cutoff_ge ha)
  have h₀ := zero_le_one.trans hl
  have hm := ho.inside
  refine (K.common h hb hR hR' hq (cutoff_ge ha) (by omega : m ≤ k) hne hs _
    (observed ξ x)).trans ?_
  unfold totalBill
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_left
  apply add_le_add
  · have he := p.cover_le (guardRate A*k*1) (by positivity) hne x
    rw [terminal,mainBill,readWeight]
    refine le_trans (le_of_eq (by ring :
      2 * ((cutoff A+B) * ((q:ℝ)^2 + q*‖outcome c e false x‖^2)) * weight (observed ξ x) =
      2*(cutoff A+B) * ((q:ℝ)^2 * weight (observed ξ x) +
        q*(‖outcome c e false x‖^2 * weight (observed ξ x))))) ?_
    have hw := weight_nonneg (observed ξ x)
    gcongr
  rw [leftover_observed,discardedBill,readWeight,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (p.cover_le _ (by positivity) hne x) (weight_nonneg _)) (levelPrice_nn _ _ _)

end Chain.Choice

end QuantumSwitch.Accuracy.Optimal.Moments
