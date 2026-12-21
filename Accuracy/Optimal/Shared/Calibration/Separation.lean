import Accuracy.Optimal.Shared.Calibration.Relative
import Accuracy.Optimal.Shared.Calibration.ThinNet

/-! # Simultaneous separation of all thin tensor legs -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian Lower.Frame

variable {k n m q j : ℕ} {r δ : ℝ}

def SpreadOut (m : ℕ) (δ : ℝ) (p : Orient (Pair k) n) : Prop :=
  ∀ a d, a ≠ d → ThinBound m (relative p a d) δ

theorem spreadOut_closed (m : ℕ) (δ : ℝ) :
    IsClosed {p : Orient (Pair k) n | SpreadOut m δ p} := by
  simp only [SpreadOut,ThinBound,Set.ofPred_forall]
  repeat' (apply isClosed_iInter; intro)
  exact isClosed_le (by fun_prop)
    continuous_const

variable [NeZero k]

theorem spreadOut_failure (hq : 0 < q) (hr : 0 < r) (hj : 0 < j)
    (hd : 8*r + 2*(q:ℝ)⁻¹ ≤ δ)
    (hs : 2 * (spread n * Real.sqrt (j / (k:ℝ)^2)) ≤ r) :
    (draws (Pair k) n).real {p | SpreadOut m δ p}ᶜ ≤
      ((n:ℝ) * (netCount q k m:ℝ))^2 * (4 * (Real.exp (-(j:ℝ)) * (2+r) / r)) := by
  classical
  obtain ⟨s,hc,hu,he⟩ := thin_net k m hq
  let t := (Finset.univ : Finset (Fin n)) ×ˢ s
  let f (z : (Fin n × Vec (Pair k)) × Fin n × Vec (Pair k)) :=
    {p : Orient (Pair k) n | z.1.1 ≠ z.2.1 ∧
      4*r ≤ ‖test z.1.2 z.2.2 (relative p z.1.1 z.2.1)‖}
  let b := 4 * (Real.exp (-(j:ℝ)) * (2+r) / r)
  have hb : 0 ≤ b := by unfold b; positivity
  have h (z) (hz : z ∈ t ×ˢ t) : (draws (Pair k) n).real (f z) ≤ b := by
    obtain ⟨⟨a,x⟩,d,y⟩ := z
    simp only [t,Finset.mem_product,Finset.mem_univ,true_and] at hz
    by_cases had : a = d
    · simpa [f,had] using hb
    simp only [f,had,ne_eq,not_false_eq_true,true_and]
    apply relative_tail had (hu x hz.1) (hu y hz.2) hr hj
    simpa [Pair,Fintype.card_prod,sq] using hs
  have hh (p : Orient (Pair k) n) (hp : ∀ z ∈ t ×ˢ t, p ∉ f z) :
      p ∉ {p | SpreadOut m δ p}ᶜ := by
    apply not_not.mpr
    intro a d had
    have hi := he (relative p a d) (4*r) (by positivity) (relative_norm p a d) (by
      intro x hx y hy
      exact le_of_not_ge fun hw => hp ((a,x),d,y) (by simp [t,hx,hy]) ⟨had,hw⟩)
    intro e g P Q hP hQ hR hS
    exact (hi e g P Q hP hQ hR hS).trans (by linarith)
  refine (union_bound f hh h).trans (mul_le_mul_of_nonneg_right ?_ hb)
  rw [Finset.card_product,Nat.cast_mul,← sq]
  apply pow_le_pow_left₀ (by positivity)
  rw [show t.card = n * s.card by simp [t],Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
