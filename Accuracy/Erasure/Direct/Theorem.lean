import Accuracy.Erasure.Direct.Stages
import Accuracy.Erasure.Direct.Tests
import QuantumSwitch.QueryComplexity.Dilation

/-!
# Direct small-error dilation lower bound from the first return

This proof never converts a provider into a switch circuit. It needs only
the single waiting-input intervention and the fact that the two ideal calls
use one common draw. In particular the draw need not be Haar distributed.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure.Direct
open Circuit Cut

open Score

variable {T E : Register} {S : Type} [DecidableEq S] {Ω : Finset S} {ε : ℝ}

/-- The first-return argument for any inventory. The joint test is assumed
only on the actual user intervention needed in the proof. -/
theorem waiting
    (c : Provider (homPorts S T) T (T.tensor E) T Ω)
    (hs : ∀ A : Channel T T, ∃ μ : DilationLaw A E,
      JointErrorAt μ (wait (T.tensor E) T) (use c A) ε)
    (hd : 3 ≤ Fintype.card T) (hε : 0 < ε) (he : ε ≤ threshold 8) :
    rate 8 * ((Fintype.card T - 1 : ℕ) : ℝ)^2 / Real.sqrt ε ≤ (Ω.card : ℝ) := by
  let k := Fintype.card T - 1
  have hk : 2 ≤ k := by unfold k; omega
  let i : Fin k := ⟨0, by omega⟩
  let : Nonempty (Fin k) := ⟨i⟩
  let f : Option (Fin k) ≃ T := Fintype.equivOfCardEq (by simp; unfold k; omega)
  obtain ⟨V,hv,hp,_⟩ := code_basis f
  obtain ⟨J,D,hD⟩ := stages c
  let e := f none
  let x₀ := f (some i)
  have hb := Cut.lower (w := 1) V (records D V e x₀) (by simpa using hk)
    (by norm_num) le_rfl hε he (degree D hD) (polynomial D V e x₀)
    (fun _ h₀ h₁ K L => three_tests D hD V e x₀ K L hp hv hε.le hs h₀ h₁)
  rw [Fintype.card_fin] at hb
  exact hb

/-- A simultaneous guarantee for all user operations gives the required
joint test, with no assumptions on the branch probabilities. -/
theorem provider {q : ℕ} {μ : LawFamily T E} {c : DilationCircuit T E q}
    (hs : c.Simulates μ ε)
    (hd : 3 ≤ Fintype.card T) (hε : 0 < ε) (he : ε ≤ threshold 8) :
    rate 8 * ((Fintype.card T - 1 : ℕ) : ℝ)^2 / Real.sqrt ε ≤ (q : ℝ) := by
  have hb := waiting c (fun A => ⟨μ A, hs A T (T.tensor E) _⟩) hd hε he
  simpa [aNames] using hb

theorem cost (μ : LawFamily T E)
    (hd : 3 ≤ Fintype.card T) (hε : 0 < ε) (he : ε ≤ threshold 8) :
    (⌈rate 8 * ((Fintype.card T - 1 : ℕ) : ℝ)^2 / Real.sqrt ε⌉₊ : ℕ∞) ≤
      costFor T E μ ε := by
  apply le_minimumCost_iff.mpr
  rintro q ⟨c,hs⟩
  exact Nat.ceil_le.mpr (provider hs hd hε he)

/-- Direct conclusion of the dilation paragraph following A.S2.1. -/
theorem dilation :
    ∃ a ε₀ : ℝ, 0 < a ∧ 0 < ε₀ ∧ ∀ (T : Register) [Nonempty T], 3 ≤ Fintype.card T →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (⌈a * ((Fintype.card T - 1 : ℕ) : ℝ)^2 / Real.sqrt ε⌉₊ : ℕ∞) ≤ D T ε := by
  refine ⟨rate 8, threshold 8, rate_pos _, threshold_pos _, ?_⟩
  intro T _ hd ε hε he
  exact cost (T := T) (E := T.tensor T) (canonical T) hd hε he

end QuantumSwitch.Accuracy.Erasure.Direct
