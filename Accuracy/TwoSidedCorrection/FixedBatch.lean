import Accuracy.TwoSidedCorrection.FixedOrder

/-!
# A serial realization of each parallel block

The fixed order is carried as a witness along with the evaluation
identity. Every name occurs exactly once in the witness.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open QIT

noncomputable section

variable {S : Type} [DecidableEq S] {p : S → Ports}
  {X Y : Register} {Ω : Finset S} {l : List S}

theorem Follows.inventory {c : Circuit p X Y Ω} (h : Follows c l) :
    l.toFinset = Ω ∧ l.Nodup := by
  induction c generalizing l with
  | finish _ =>
    rw [Follows] at h
    simp [h]
  | query s hs R next ih =>
    rw [Follows] at h
    obtain ⟨u,rfl,hc⟩ := h
    obtain ⟨hu,hn⟩ := ih hc
    have hsu : s ∉ u := by simpa [← hu] using hs
    simp [hu,hn,hsu]
  | branch M next ih =>
    rw [Follows] at h
    obtain ⟨i,hi⟩ := h
    exact ih i (hi i).2

theorem fixed_batch (T : Register) (Ω : Finset S) :
    ∃ (c : Circuit (Circuit.homPorts S T) (Circuit.power T Ω.card) (Circuit.power T Ω.card) Ω)
      (l : List S), Follows c l ∧
      ∀ A : Channel T T, c.run (fun _ => A.map) = (A.tensorPower Ω.card).map := by
  induction Ω using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty]
    exact ⟨.finish Channel.unit, [], rfl, fun _ => rfl⟩
  | @insert s Ω hs ih =>
    rw [Finset.card_insert_of_notMem hs]
    obtain ⟨c,l,hl,hc⟩ := ih
    refine ⟨.query s hs (Circuit.power T Ω.card) (c.onRight T),s :: l,?_,fun A => ?_⟩
    · exact ⟨l,rfl,hl.onRight T⟩
    change ((c.onRight T).run (fun _ => A.map)).comp
      (Circuit.extend (Circuit.power T Ω.card) A.map) =
        MatrixMap.kron A.map (A.tensorPower Ω.card).map
    rw [Circuit.run_onRight, hc]
    exact Circuit.separate A.map (A.tensorPower Ω.card).map

theorem fixed_batch_size (T : Register) (Ω : Finset S) (n : ℕ) (h : Ω.card = n) :
    ∃ (c : Circuit (Circuit.homPorts S T) (Circuit.power T n) (Circuit.power T n) Ω)
      (l : List S), Follows c l ∧
      ∀ A : Channel T T, c.run (fun _ => A.map) = (A.tensorPower n).map := by
  subst n
  exact fixed_batch T Ω

end

end QuantumSwitch.Accuracy.TwoSided
