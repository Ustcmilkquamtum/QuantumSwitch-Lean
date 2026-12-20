import Accuracy.Lower.Encoded.Inventory

/-! # Ordinary calls in the two classically selected orders -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT

variable {S : Type} [DecidableEq S] {T : Register}

abbrev Ordinary (T : Register) (Ω : Finset S) := Circuit (Circuit.homPorts S T) T T Ω

theorem discard_all (τ : State T) (Ω : Finset S) :
    ∃ c : Ordinary T Ω, ∀ (F : S → Channel T T) (ρ : CMatrix T),
      c.run (fun i => (F i).map) ρ = ρ := by
  induction Ω using Finset.induction_on with
  | empty => exact ⟨.finish (Channel.idChannel T),fun _ ρ => Circuit.id_apply ρ⟩
  | @insert s Ω hs ih =>
    obtain ⟨c,hc⟩ := ih
    let d := c.pre (X := T.tensor T) (Channel.traceOutLeft T T)
    let a : Circuit (Circuit.homPorts S T) (T.tensor T) T (insert s Ω) := .query s hs T d
    refine ⟨a.pre (X := T) (Circuit.insertDummy T τ),fun F ρ => ?_⟩
    rw [Circuit.run_pre,LinearMap.comp_apply]
    unfold a d
    rw [Circuit.run,Circuit.run_pre,LinearMap.comp_apply,LinearMap.comp_apply,hc]
    exact Circuit.dummy_return τ (F s).map (F s).tracePreserving ρ

theorem ordered_calls (τ : State T) [Fintype S] (s t : S) (hst : s ≠ t) :
    ∃ c : Ordinary T (Finset.univ : Finset S), ∀ (F : S → Channel T T) (ρ : CMatrix T),
      c.run (fun i => (F i).map) ρ = (F t).map ((F s).map ρ) := by
  let Ω : Finset S := Finset.univ \ {s,t}
  obtain ⟨d,hd⟩ := discard_all (T := T) τ Ω
  have ht : Disjoint {t} Ω := Finset.disjoint_singleton_left.mpr (by simp [Ω])
  have hs : Disjoint {s} ({t} ∪ Ω) :=
    Finset.disjoint_singleton_left.mpr (by simp [Ω,hst])
  let u : Ordinary T ({t} ∪ Ω) := (Circuit.call _ t).seq d ht
  let v : Ordinary T ({s} ∪ ({t} ∪ Ω)) := (Circuit.call _ s).seq u hs
  have he : {s} ∪ ({t} ∪ Ω) = Finset.univ := by
    ext i
    by_cases hi : i = s <;> by_cases hj : i = t <;> simp [hi,hj,Ω]
  refine ⟨v.castSlots he,?_⟩
  intro F ρ
  unfold v u
  rw [Circuit.run_castSlots,Circuit.run_seq,Circuit.run_seq,Circuit.run_call,
    Circuit.run_call,LinearMap.comp_apply,LinearMap.comp_apply,hd]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
