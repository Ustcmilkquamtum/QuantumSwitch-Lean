import QuantumSwitch.Circuits.Retention
import QuantumSwitch.Circuits.Kraus

/-!
# Relabelling retained occurrences

An embedding from the new names to the old ones suffices, including the
case of an empty inventory. No inverse on the discarded names is required.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Circuit

variable {S L : Type} [DecidableEq S] [DecidableEq L]
variable {T P F : Register} {Ω : Finset S} {Δ : Finset L}

theorem relabel (c : Circuit (homPorts S T) P F Ω) (e : L ↪ S)
    (he : Ω = Δ.map e) :
    ∃ d : Circuit (homPorts L T) P F Δ, ∀ U : S → MatrixMap T T,
      d.run (fun i => U (e i)) = c.run U := by
  induction c generalizing Δ with
  | finish D =>
    obtain rfl := Finset.empty_eq_map.mp he
    exact ⟨.finish D, fun _ => rfl⟩
  | @query F Ω s hs R next ih =>
    obtain ⟨i,hi,ei⟩ := Finset.mem_map.mp (he ▸ Finset.mem_insert_self s Ω : s ∈ Δ.map e)
    have he' : Ω = (Δ.erase i).map e := by
      rw [Finset.map_erase, ei, ← he, Finset.erase_insert hs]
    obtain ⟨d,hd⟩ := ih he'
    refine ⟨(query i (Finset.notMem_erase i Δ) R d).castSlots (Finset.insert_erase hi), ?_⟩
    intro U
    rw [run_castSlots, run, run, hd]
    subst s
    rfl
  | branch M next ih =>
    choose d hd using fun i => ih i he
    refine ⟨.branch M d, ?_⟩
    intro U
    rw [run, run]
    exact Finset.sum_congr rfl (fun i _ => by rw [hd i])

/-- Extract and rename the occurrences indexed by L. All other calls can
be filled by arbitrary fixed channels, independently of their names. -/
theorem extract_named [Fintype L] (c : Circuit (homPorts S T) P F Ω)
    (e : L ↪ S) (he : Finset.univ.map e ⊆ Ω) (D : S → Channel T T) :
    ∃ d : Circuit (homPorts L T) P F Finset.univ,
      ∀ U : S → MatrixMap T T, d.run (fun i => U (e i)) =
        c.run (fun s => if s ∈ Finset.univ.map e then U s else (D s).map) := by
  obtain ⟨d,hd⟩ := (c.retain (Finset.univ.map e) D).relabel e (Finset.inter_eq_right.mpr he)
  exact ⟨d, fun U => (hd U).trans (run_retain _ _ _ _)⟩

end QuantumSwitch.Circuit
