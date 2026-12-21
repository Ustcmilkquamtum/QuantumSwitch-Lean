import Accuracy.Optimal.Moments.Charge
import Accuracy.Optimal.Moments.OrderBudget

/-! # The common threshold absorbs both finite averages -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

variable {s : Finset (Vec (Fin k))}

omit [NeZero k] in
theorem net_cost (ha : 1 ≤ A) (hq : 0 < (q:ℝ)) (ho : OrderBudget A k m)
    (hs : s.card ≤ 9^(2*k)) :
    s.card * (symDimension k (m+1) * ((readRate A*q)^(m+1))^2) /
      (cutoff A * (q:ℝ)^2)^m ≤ readRate A^2 * (q:ℝ)^2 := by
  have ht := zero_lt_one.trans_le (cutoff_ge ha)
  have hk := ho.inside
  have hc : (s.card:ℝ) ≤ 9^(2*k) := by exact_mod_cast hs
  have h₁ := (mul_le_mul_of_nonneg_right hc (symDimension_pos (by omega : 0 < k) (m+1)).le).trans
    (net_price ho)
  apply (div_le_iff₀ (by positivity)).mpr
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans_eq ?_
  rw [cutoff,pow_succ]
  simp only [mul_pow]
  ring

namespace Chain.DataBounds
variable {P : Chain k q} {D : P.Split} (h : DataBounds D A r)
include h

theorem net (hs : TestNet s) (hc : s.card ≤ 9^(2*k)) (ho : OrderBudget A k m) (hne : c ≠ e)
    {w : Packed L k q P.Last} (ht : Tracks a P.run w)
    (hr : ∀ u, Ready (mix u L q) (width A (load q k)) (exponent A) w) :
    Charge (fun x => (∑ t ∈ s, bundleMass c e (reflect t) (m+1) w x) /
      (cutoff A * (q:ℝ)^2)^m) (readRate A^2*(q:ℝ)^2) := by
  have hh (t) (h₀ : t ∈ s) : Charge (bundleMass c e (reflect t) (m+1) w)
      (symDimension k (m+1)*((readRate A*q)^(m+1))^2) :=
    ⟨bundleInt hne (reflected hs t h₀) _ _,h.high hne (reflected hs t h₀)
      (Nat.succ_pos _) ho.inside ho.rate ht hr⟩
  have hu := zero_lt_one.trans_le (cutoff_ge h.large)
  exact ((Charge.sum s hh).divide (by positivity)).pay (net_cost h.large h.budget_positive ho hc)

end Chain.DataBounds

end QuantumSwitch.Accuracy.Optimal.Moments
