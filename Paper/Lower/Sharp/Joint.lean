import Paper.Lower.Sharp.Projection
import Paper.Lower.Sharp.Temporal
import Paper.Lower.Sharp.Finite

/-!
# A common pair of physical statistics for every noise probability

No correctness hypothesis on the circuit is used for these two-sided
interference bounds.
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

variable {T : Register} {M N : ℕ}

/-- The two statistics use a single padded comb, one joint law, and
identical Bernoulli weights. The projection witnesses refer to the
polynomials of that same comb. -/
def FromJoint (c : SwitchCircuit T M N) (r : ℕ) (f g : ℝ → ℝ) : Prop :=
  ∃ (_ : Nonempty T), ∃ (_ : Nonempty (Fin r)),
    ∃ (ι : T ↪ T × Fin r) (L : Plan T (Fin r) (M+N) (2*(M+N))),
    L.Realizes c ∧
    (∀ η, f η = meanSignal L ι η ∧ g η = meanOpen L ι η) ∧
    ∀ s, let a := (L.A \ s).card
         let b := (L.B \ s).card
         Projection ι 2560024 a b (M+N) (L.model s 0) ∧
         Projection ι 2560024 b a (M+N) (fun t => Haar.exchanged (L.model s 1 t))

def Joint (G C O : ℝ) (d q r : ℕ) (f g : ℝ → ℝ) : Prop :=
  ∀ (j : ℕ) (η τ : ℝ), Admissible 0 η τ C d r q j →
    |f η - g η| ≤ meanCost G O d r q ∧ |g η| ≤ temporalCost η τ G C O d r q j

theorem circuit_joint (c : SwitchCircuit T M N) (r : ℕ) :
    ∃ f g : ℝ → ℝ, 1000 ≤ r → r ≤ Fintype.card T →
      FromJoint c r f g ∧
      Joint Haar.gramConstant 65536 2560024 (Fintype.card T) (M+N) r f g := by
  by_cases h : 1000 ≤ r ∧ r ≤ Fintype.card T
  · obtain ⟨hr,hd⟩ := h
    have hrt : 0 < r := by omega
    let hT : Nonempty T := Fintype.card_pos_iff.mp (hrt.trans_le hd)
    let hR : Nonempty (Fin r) := ⟨⟨0,hrt⟩⟩
    let ι : T ↪ T × Fin r := ⟨fun x => (x,⟨0,hrt⟩),fun _ _ h => congrArg Prod.fst h⟩
    let e : Fin r ↪ T := (Fin.castLEEmb hd).trans (Fintype.equivFin T).symm.toEmbedding
    let ρ : Fin r ↪ T × T := ⟨fun i => (e i,e i),fun _ _ h => e.injective (congrArg Prod.fst h)⟩
    obtain ⟨L,hL⟩ := Plan.exists_plan c ρ le_rfl
    have hr' : 1000 ≤ Fintype.card (Fin r) := by simpa using hr
    have hd' : Fintype.card (Fin r) ≤ Fintype.card T := by simpa using hd
    have H := Gaussian.orbit_bounds ι hr' hd'
    refine ⟨meanSignal L ι,meanOpen L ι,fun _ _ => ⟨⟨hT,hR,ι,L,hL,fun _ => ⟨rfl,rfl⟩,?_⟩,?_⟩⟩
    · intro s
      exact projection_orders ι H (by omega) (L.hom s 0) (L.size ι s 0)
        (L.hom s 1) (L.size ι s 1) ((Finset.card_le_card Finset.sdiff_subset).trans L.a)
        ((Finset.card_le_card Finset.sdiff_subset).trans L.b)
    · intro j η τ h
      have ha : Admissible 0 η τ 65536 (Fintype.card T) (Fintype.card (Fin r)) (M+N) j :=
        by simpa using h
      have hg : Gaussian.meanOrder ι ≤
          gramCost Haar.gramConstant (Fintype.card T) (Fintype.card (Fin r)) :=
        Haar.gram_order ι hd'
      have hu := quad_mean L ι H ha.rank hg ha.noise_pos.le ha.noise_le
      have hv := temporal_bound L ι ha H hg
        (Environment.haar_measurable ι _) (Environment.haar_bad ι hr' hd' le_rfl)
      simpa only [Fintype.card_fin] using And.intro hu hv
  · exact ⟨0,0,fun hr hd => (h ⟨hr,hd⟩).elim⟩

end

end QuantumSwitch.Paper.Lower.Sharp
