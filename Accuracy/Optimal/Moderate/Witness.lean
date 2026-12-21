import Accuracy.Optimal.Moderate.EvaluationPath
import Accuracy.Optimal.Moderate.Gaussian.Result

/-!
# Constructing the measured quantities from the actual circuit

The three families of real observations below are obtained using one
schedule for every geometry and both private unitary frames.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Prior Prior.Experiment

variable {k n d M N q : ℕ} [NeZero k] {p ε α : ℝ} {R : Thresholds k}

theorem alternating_tests {D : Protocol k n} (h : AlternatingSimulation D ε)
    (hp : 0 ≤ p) (hu : p ≤ 1) (he : ε ≤ p) :
    Tests D p ε (firstSlots n) (lastSlots n) := by
  refine ⟨hp,hu,he,slots_disjoint n,slots_cover n,?_⟩
  rintro ⟨G,U,S⟩ ⟨H,V,T⟩ (hS : S = _) (hT : T = _)
  subst S T
  exact correct_of_alternating h hp hu G H U V

structure Observations (L : Limits R n p) (ε α V : ℝ) (O H : List Bool → ℝ) : Prop where
  visible : p*α^2/8 ≤ V + Prior.C^2*(4*ε)
  initial : V ≤ α^2*O [] + (k:ℝ)^4 * (leak k n 0 + (k:ℝ)^2 * leak k n 1)
  step : ∀ w, O w ≤ H w + α^2 * (O (true::w) + O (false::w)) +
    (k:ℝ)^8 * (leak k n (2*w.length+2) + 2*((k:ℝ)^2 * leak k n (2*w.length+3)))
  openBound : ∀ w, O w ≤ (k:ℝ)^2 * Prior.C^2 * L.depth w.length
  closeBound : ∀ w, H w ≤ L.depth w.length
  first : H [] ≤ p/32

theorem circuit_observations (hk : 200 ≤ k) (hd : 8*k ≤ d) (hq : M+N ≤ q)
    {c : SwitchCircuit (.dim d) M N} (hc : c.Simulates ε) (L : Limits R (2*q) p)
    (he : ε ≤ p) (ha : 0 ≤ α) (hb : α*Prior.C^2 ≤ 1/2)
    {a : ℝ} (hz : 0 < a) (hh : L.halfPrice ε a ≤ a*p/32) :
    ∃ V O H, Observations L ε α V O H := by
  obtain ⟨D,hD⟩ := schedule hd hq hc
  obtain ⟨law⟩ := exists_law k hk
  let E : Experiment D (firstSlots (2*q)) (lastSlots (2*q)) p ε α :=
    ⟨law,alternating_tests hD L.hp L.hu he,ha,hb⟩
  exact ⟨E.visibleValue.re, (fun w => (E.openValue w).re), (fun w => (E.closeValue w).re),
    E.tested_visible hk,E.tested_initial,E.tested_step,E.tested_open L,E.tested_close L,
    E.tested_first L hz hh⟩


end QuantumSwitch.Accuracy.Optimal.Moderate
