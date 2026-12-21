import Accuracy.Optimal.Precision.PaidSignal

/-!
# From uniform costs to the original adaptive lower bound
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Capture

def scale (k q : ℕ) := (load q k)^3 + k * (load q k)^2

def UniformCosts (K : ℕ) [NeZero K] (c B : ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → Real.sqrt k ≤ load q k →
    ∀ (S : Setting k K q (radius k q c)), S.c = c → S.B = B →
    Prior.Allowed S.O (price q k) S.G →
    ∀ (C : Circuit k K (2*q)) (a : Tag K),
      ∃ (D : Marks k q (S.privateSpace C a))
          (mask : CMatrix (Hidden k (S.privateSpace C a))),
        D.left = (S.campaign a).aMark S.B C.env ∧
        (S.capture C a).Costs S.G S.O a D mask (A * scale k q)

theorem reduce [NeZero K] {c B : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) (hB : 1 ≤ B)
    (hj : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ O : Angles k K, CalibrationCode O c B)
    (hh : UniformCosts K c B) : PrecisionEstimate := by
  obtain ⟨i,hi⟩ := hj
  obtain ⟨A,hA,j,hj⟩ := hh
  have hp : 0 < A := zero_lt_one.trans_le hA
  refine ⟨K,NeZero.pos K,1/524288/A,by positivity,
    max (max i j) (max 1 (Fintype.card (Prior.Index K))),?_⟩
  intro d k M N q ε hk hd _ he _ hq h C hC
  have ki : i ≤ k := by omega
  have kj : j ≤ k := by omega
  have kl : Fintype.card (Prior.Index K) ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  obtain ⟨O,hO⟩ := hi k ki
  obtain ⟨P,hP⟩ := schedule hd hq hC
  change 1/524288/A ≤ hurdle k q ε
  by_contra! hr
  have hb := hr.le.trans (div_le_self (by norm_num) hA)
  have ht : ε * (A * scale k q) ≤ 1/524288 := by
    rw [show ε * (A * scale k q) = hurdle k q ε * A by unfold hurdle scale; ring]
    exact ((lt_div_iff₀ hp).mp hr).le
  obtain ⟨G,a,hg,ha⟩ := detect P hP he.le kl h O hc hc' hB hO hb
  let S := ceilingSetting G O hc hc' hB hO h
  obtain ⟨D,mask,hl,hd'⟩ := hj kj h S rfl rfl hg P a
  exact (not_lt_of_ge (S.cost_contradiction P a hP he.le ht D mask hl hd' hO.1)) ha

end QuantumSwitch.Accuracy.Optimal.Precision
