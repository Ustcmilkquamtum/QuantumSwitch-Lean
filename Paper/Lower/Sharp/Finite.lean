import Paper.Lower.Sharp.Mean
import Paper.Lower.Environment.Random
import QuantumSwitch.Gaussian.MeanCap
import QuantumSwitch.Haar.Gram

/-!
# One finite experiment works for every cutoff and Young parameter

All noise probabilities refer to the same comb. The embedding of the
active records depends on the rank and the target dimension.
-/

namespace QuantumSwitch.Paper.Lower.Sharp

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Estimate
noncomputable section

def Interval (ε G C O : ℝ) (d q r : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ (j : ℕ) (η τ : ℝ), Admissible ε η τ C d r q j →
    lower ε η G d r ≤ f η ∧ f η ≤ upper η τ G C O d r q j

def Sampled (ε G C O : ℝ) (d q : ℕ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ r, 1000 ≤ r → r ≤ d → Interval ε G C O d q r (f r)

variable {T : Register} {M N : ℕ} {ε : ℝ}

/-- A physical witness to the statistic, valid for the whole noise family. -/
def FromCircuit (c : SwitchCircuit T M N) (r : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ (_ : Nonempty T), ∃ (_ : Nonempty (Fin r)),
    ∃ (ι : T ↪ T × Fin r) (L : Plan T (Fin r) (M+N) (2*(M+N))),
    L.Realizes c ∧ ∀ η, f η = meanSignal L ι η

theorem circuit_interval (c : SwitchCircuit T M N) (hs : c.Simulates ε)
    (r : ℕ) (hr : 1000 ≤ r) (hd : r ≤ Fintype.card T) :
    ∃ f : ℝ → ℝ, FromCircuit c r f ∧
      Interval ε Haar.gramConstant 65536 2560024 (Fintype.card T) (M+N) r f := by
  have hrt : 0 < r := by omega
  let hT : Nonempty T := Fintype.card_pos_iff.mp (hrt.trans_le hd)
  let hR : Nonempty (Fin r) := ⟨⟨0,hrt⟩⟩
  let ι : T ↪ T × Fin r := ⟨fun x => (x,⟨0,hrt⟩),fun _ _ h => congrArg Prod.fst h⟩
  let e : Fin r ↪ T := (Fin.castLEEmb hd).trans (Fintype.equivFin T).symm.toEmbedding
  let ρ : Fin r ↪ T × T := ⟨fun i => (e i,e i),fun _ _ h => e.injective (congrArg Prod.fst h)⟩
  obtain ⟨L,hL⟩ := Plan.exists_plan c ρ le_rfl
  refine ⟨meanSignal L ι,⟨hT,hR,ι,L,hL,fun _ => rfl⟩,?_⟩
  intro j η τ h
  have hr' : 1000 ≤ Fintype.card (Fin r) := by simpa using hr
  have hd' : Fintype.card (Fin r) ≤ Fintype.card T := by simpa using hd
  have ha : Admissible ε η τ 65536 (Fintype.card T) (Fintype.card (Fin r)) (M+N) j :=
    by simpa using h
  have hg : Gaussian.meanOrder ι ≤
      gramCost Haar.gramConstant (Fintype.card T) (Fintype.card (Fin r)) :=
    Haar.gram_order ι hd'
  have hl := signal_lower L ι c hL hs ha hg
  have hu := signal_upper L ι ha (Gaussian.orbit_bounds ι hr' hd') hg
    (Environment.haar_measurable ι _) (Environment.haar_bad ι hr' hd' le_rfl)
  simpa only [Fintype.card_fin] using And.intro hl hu

theorem circuit_signal (c : SwitchCircuit T M N) (hs : c.Simulates ε) :
    ∃ f : ℕ → ℝ → ℝ, (∀ r, 1000 ≤ r → r ≤ Fintype.card T → FromCircuit c r (f r)) ∧
      Sampled ε Haar.gramConstant 65536 2560024 (Fintype.card T) (M+N) f := by
  have hx (r : ℕ) : ∃ f : ℝ → ℝ, 1000 ≤ r → r ≤ Fintype.card T →
      FromCircuit c r f ∧
      Interval ε Haar.gramConstant 65536 2560024 (Fintype.card T) (M+N) r f := by
    by_cases h : 1000 ≤ r ∧ r ≤ Fintype.card T
    · obtain ⟨f,hf⟩ := circuit_interval c hs r h.1 h.2
      exact ⟨f,fun _ _ => hf⟩
    · exact ⟨0,fun hr hd => (h ⟨hr,hd⟩).elim⟩
  choose f hf using hx
  exact ⟨f,fun r hr hd => (hf r hr hd).1,fun r hr hd => (hf r hr hd).2⟩

end

end QuantumSwitch.Paper.Lower.Sharp
