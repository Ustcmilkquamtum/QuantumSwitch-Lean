import Accuracy.Optimal.Precision.Timeline
import Accuracy.Optimal.Precision.Radius

/-!
# The two steering inequalities on the private branches

The selected set can be any deterministic list of interest. In the word
estimate the intervention still ranges over every physical A call, even
when the selected list ends strictly before the last physical query.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments Shared
open scoped MatrixOrder ComplexOrder Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 850000

variable [NeZero k] [NeZero K] {q R : ℕ}

def chosen (a : Tag K) (s : Finset (Fin q)) (t : Fin q) : Option (Tag K) :=
  if t ∈ s then some a else none

namespace Setting

variable (S : Setting k K q R) (C : Circuit k K (2*q)) (F : Frames k K) (p : Trial K)
   (a : Fin q → Option (Tag K))

abbrev output (Z : Register) := (S.protocol a).outside C Z

def monitored {Z : Register} (L : Matrix Z (External k K) ℂ) :=
  (S.protocol a).watched C (S.init a) S.G S.O F p L

def Estimates (B : ℝ) : Prop :=
  ∀ {Z : Register} {L : Matrix Z (External k K) ℂ}, Bound 1 L →
    ∀ (J : Readout k (S.output C a Z)) (c e : Bit), c ≠ e →
    (∀ V, J.block c e (S.monitored C F p a L V) ≤ B * (k : ℝ)^3 * load q k) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1/Real.sqrt (k*load q k) → Bound (z^2) (metric S.G) →
      J.word c e (S.monitored C F p a L) ≤ B * (q : ℝ)^2)

theorem estimates {A B : ℝ} {k₀ : ℕ} (hs : Steering A B k₀)
    (hk : k₀ ≤ k) (hL : Real.sqrt k ≤ load q k)
    (ha : 4 ≤ A) (hb : Fintype.card (Key K) * (6 * (R : ℝ)) ≤ A*k*load q k) :
    S.Estimates C F p a B :=
  hs hk hL _ C _ _ _ F p (S.budget_valid a ha hb) (S.protocol_valid a)

end Setting

theorem monitored_estimates (hb : RecordEstimate) (hw : PrefixEstimate)
    (K : ℕ) [NeZero K] {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ, ∀ {k q : ℕ} [NeZero k], k₀ ≤ k →
      Real.sqrt k ≤ load q k → ∀ (S : Setting k K q (radius k q c))
      (C : Circuit k K (2*q)) (F : Frames k K) (p : Trial K)
      (a : Fin q → Option (Tag K)), S.Estimates C F p a B := by
  have ha := monitorCost_ge K c
  obtain ⟨B,hB,k₀,hs⟩ := steering_estimates hb hw ((by norm_num : (1:ℝ) ≤ 4).trans ha)
  refine ⟨B,hB,k₀,?_⟩
  intro k q _ hk h S C F p a
  exact S.estimates C F p a hs hk h ha (monitorCost_bound K hc h)

end QuantumSwitch.Accuracy.Optimal.Precision
