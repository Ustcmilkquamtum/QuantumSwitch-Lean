import Paper.Exact.Dilation

/-!
# Two independent runs of a circuit with a single channel label

The two executions have disjoint names. They can each make history-dependent
decisions. The black box in the middle may act on a different label.
-/

open QIT Finset
noncomputable section
namespace QuantumSwitch.Paper.Exact.TwoCopies

variable {T X Y : Register} {S L : Type} [DecidableEq S] [DecidableEq L] {Ω : Finset S}

/-- Move a complete circuit into a larger set of names. No filling of a new
slot is inspected. -/
theorem embed (c : Circuit (Circuit.homPorts S T) X Y Ω) (e : S ↪ L) :
    ∃ d : Circuit (Circuit.homPorts L T) X Y (Ω.map e),
      ∀ U : L → MatrixMap T T, d.run U = c.run (fun i => U (e i)) := by
  induction c with
  | finish D =>
    rw [Finset.map_empty]
    exact ⟨.finish D, fun _ => rfl⟩
  | @query F Δ s hs R next ih =>
    obtain ⟨d,hd⟩ := ih
    have he : e s ∉ Δ.map e := by simpa using hs
    rw [Finset.map_insert]
    refine ⟨.query (e s) he R d,fun U => ?_⟩
    rw [Circuit.run, Circuit.run, hd]
  | branch M next ih =>
    choose d hd using ih
    refine ⟨.branch M d, fun U => ?_⟩
    rw [Circuit.run, Circuit.run]
    exact sum_congr rfl fun i _ => by rw [hd i]

def first (q : ℕ) : Fin q ↪ Slots (q+q) 1 :=
  ⟨fun i => .inl (Fin.castAdd q i), by
    intro i j h
    have he := congrArg Fin.val (Sum.inl.inj h)
    exact Fin.ext he⟩

def last (q : ℕ) : Fin q ↪ Slots (q+q) 1 :=
  ⟨fun i => .inl (Fin.natAdd q i), by
    intro a b h
    apply Fin.ext
    simpa using congrArg Fin.val (Sum.inl.inj h)⟩

variable (q : ℕ)

theorem first_disjoint : Disjoint (univ.map (first q)) {bName (q+q)} := by
  simp [Finset.disjoint_singleton_right, Finset.mem_map, first, bName]

theorem last_disjoint : Disjoint (univ.map (first q) ∪ {bName (q+q)}) (univ.map (last q)) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨j,_,rfl⟩ := mem_map.mp hy
  rcases mem_union.mp hx with he | he
  · obtain ⟨i,_,hij⟩ := mem_map.mp he
    have heq := congrArg Fin.val (Sum.inl.inj hij)
    change i.val = q + j.val at heq
    omega
  simp [last,bName] at he

theorem covers : univ.map (first q) ∪ {bName (q+q)} ∪ univ.map (last q) = univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_union_of_disjoint (last_disjoint q),card_union_of_disjoint (first_disjoint q)]
  simp [Slots]

end QuantumSwitch.Paper.Exact.TwoCopies
