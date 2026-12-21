import Accuracy.Optimal.Moderate.PassEstimate

/-! # Numerical parameters for the two reversal estimates -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} [NeZero k] {p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {C : Protocol k n} {M : Machine k n}


open Thresholds

def timePrice (k n : ℕ) (p f₀ f₁ : ℝ) :=
  let aggregate := fun x a : ℝ => 2 * (f₀ * x + n * (Real.exp (-(k : ℝ)) * a))
  let opened := n * (4*p*(k:ℝ)^2)
  let column := (k:ℝ)⁻¹ * aggregate opened (k^2 * (k^2 * (n^2 * 12)))
  let late := n * (p / k * column)
  let distinct := fun x : ℝ => aggregate (n*x) (k^2 * (n^2 * Trial.distinctCost k n))
  let change := distinct (p / k * opened)
  let mark := distinct (p * (n * (p * k)))
  let joint := aggregate ((k:ℝ) * (4*k*(p*k))) (k^2 * Trial.jointRisk k)
  let same := 2 * (f₁ * (n * joint) + n * Trial.packedLoss k n)
  let early := (k : ℝ)⁻¹ * (2 * (2 * (change + mark) + same))
  2 * (late + early)

def Thresholds.price (R : Thresholds k) (n : ℕ) (p : ℝ) :=
  timePrice k n p (Flow.factor k (R.height 0)) (Flow.factor k (R.height 1))

theorem Thresholds.price_eq (R : Thresholds k) (P : Placing k n) (t : Fin n) :
    R.price n P.p = (R.trial P t).timingCost := rfl

structure Limits (R : Thresholds k) (n : ℕ) (p : ℝ) where
  time : Fin n
  g : ℕ
  h : ℕ
  count : ℕ
  rank : ℝ
  hp : 0 ≤ p
  hu : p ≤ 1
  hg : 0 < g
  hh : 0 < h
  first : 2*k ≤ h+1 ∧ 64 * n * rate p 0 ≤ (k : ℝ) * (h + 1 : ℝ)
  second : 2*k ≤ g+1 ∧ 64 * n * rate p 1 ≤ (k : ℝ) * (g + 1 : ℝ)
  enough : R.Enough n count rank
  rank_pos : 0 ≤ rank
  count_ge : 4*k ≤ count
  count_rate : (n : ℝ) * rate p 1 ≤ count

namespace Limits

variable {R : Thresholds k} (H : Limits R n p)

def setup (A B : Location k n) := Placing.regular H.hp H.hu A B

def exam (A B : Location k n) := R.trial (H.setup A B) H.time

def whole := 16 * cost k n H.g (((k : ℝ)^2 + H.h) / (k : ℝ)^2) (2*p)

def losses (ε : ℝ) :=
  R.adjustment n H.g H.h (2*p) (10*ε) (Real.exp (-(k:ℝ))) +
    2 * failedCost k n H.g H.h H.rank (2*p)

def backwards (ε : ℝ) :=
  16 * (2 * (debit k * (2 * Real.sqrt (2*ε) * Real.sqrt (R.price n p))) + H.losses ε)

theorem exam_price (A B : Location k n) : (H.exam A B).timingCost = R.price n p := rfl

omit [NeZero k] in
theorem failed_mono {w : ℝ} (hw : w ≤ 2*p) :
    failedCost k n H.g H.h H.rank w ≤ failedCost k n H.g H.h H.rank (2*p) := by
  have hr := H.rank_pos
  exact add_le_add (scoreCost_mono (by unfold width; positivity) hw le_rfl le_rfl) le_rfl

end Limits

end QuantumSwitch.Accuracy.Optimal.Moderate
