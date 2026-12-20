import Paper.Exact.TwoCopies

/-!
# Letter Corollary 1 for a single deterministic isometric output

Fixing an isometric output for each input channel would let us run the
same routine twice. Both copies have their own ordinary query names.
We impose no regularity or choice rule on the unknown-channel dependence
of the isometry.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Paper.Exact

variable {T E : Register} {q : ℕ}

abbrev SingleProvider (T E : Register) (q : ℕ) :=
  Circuit (Circuit.homPorts (Fin q) T) T (T.tensor E) Finset.univ

open TwoCopies DilationCircuit in
set_option maxHeartbeats 1200000 in
theorem run_twice (c : SingleProvider T E q) (φ : PureVector T) :
    ∃ d : SwitchCircuit T (q+q) 1, ∀ A B : Channel T T,
      d.output A B = ABA.circuit φ (c.channel (fun _ => A)) B := by
  obtain ⟨a,ha⟩ := embed c (first q)
  obtain ⟨b,hb⟩ := embed c (last q)
  let early := (a.withMemory T.controlled).pre (X := T.controlled) (ABA.prepare φ)
  let mid := tester T E (q+q)
  let late := b.withMemory (T.controlled.tensor E)
  let whole := (((early.seq mid (first_disjoint q)).seq late (last_disjoint q)).castSlots
    (covers q)).post (Z := T.controlled) (ABA.finish T E)
  refine ⟨whole,?_⟩
  intro A B
  apply Wires.channel_eq_of_map_eq
  change whole.run (fun s => (binary T (q+q) A B s).map) = _
  unfold whole early mid late
  rw [Circuit.run_post, Circuit.run_castSlots, Circuit.run_seq, Circuit.run_seq,
    Circuit.run_pre, Circuit.run_withMemory, Circuit.run_withMemory, tester_run, ha, hb]
  rfl

/-- A single invocation cannot return any exact dilation as an isometric
channel, even when the isometric representative may depend on the input. -/
theorem no_single_isometry {d : ℕ} (hd : 2 ≤ d) (c : SingleProvider (.dim d) E q) :
    ¬ ∀ A : Channel (Fin d) (Fin d), ∃ v : Dilation A E,
      c.channel (fun _ => A) = Channel.ofReferenceIsometry v.iso := by
  intro h
  let φ := basisVector (T := .dim d) (⟨0,by omega⟩ : Fin d)
  obtain ⟨s,hs⟩ := run_twice c φ
  apply no_exact_switch hd s
  intro A B
  obtain ⟨v,hv⟩ := h A
  rw [hs A B, hv, ABA.circuit_exact_of_dilation φ v.iso B A v.realizes]

end QuantumSwitch.Paper.Exact
