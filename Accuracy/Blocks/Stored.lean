import Accuracy.Blocks.Syntax

/-! # Charging the parallel preparation before the last query -/

open QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Circuit

variable {T H R₀ : Register} {S : Type} [DecidableEq S] {a : S → Bool}
  {Ω : Finset S} {s : S} {q : ℕ} {ε : ℝ}

abbrev Prep (T H : Register) (Ω : Finset S) := Circuit (homPorts S T) (.of Unit) H Ω

def attach (p : Prep T H Ω) :
    Circuit (homPorts S T) T.controlled (T.controlled.tensor H) Ω :=
  ((p.withMemory T.controlled).pre (X := T.controlled) (Program.prepare T.controlled)).post
    (Z := T.controlled.tensor H) (Channel.reindex (Equiv.prodComm H T.controlled))

theorem attach_run (p : Prep T H Ω) (h : ∀ t ∈ Ω, a t = true) (A B : Channel T T) :
    (attach p).run (fill a A B) =
      (Program.append T.controlled ((p.channel (fun _ => A)).applyState State.unit)).map := by
  have he : p.run (fill a A B) = p.run (fun _ => A.map) := by
    apply Circuit.run_congr
    intro t ht
    simp [fill,h t ht]
  rw [attach,Circuit.run_post,Circuit.run_pre,Circuit.run_withMemory,he]
  let P := p.channel (fun _ => A)
  change ((Channel.reindex (Equiv.prodComm H T.controlled)).comp
    ((P.prod (Channel.idChannel T.controlled)).comp (Program.prepare T.controlled))).map = _
  apply LinearMap.ext
  intro X
  rw [Wires.comp_map,Program.prepare_prod_map,Wires.reindex_map,Program.append_map]
  ext ⟨i,j⟩ ⟨k,l⟩
  change P.map 1 j l * X i k = X i k * P.map 1 j l
  rw [mul_comm]

theorem physical (p : Prep T H Ω) (read : Channel (T × H) T)
    (h : ∀ t ∈ Ω, a t = true) (hs : a s = false) :
    ∃ c : Machine S T (Ω ∪ {s}), Prescribed a c ∧ ∀ A B : Channel T T,
      process a c A B = qSwitch (Program.decode read
        ((p.channel (fun _ => A)).applyState State.unit)) B := by
  obtain ⟨R,pre,post,hw⟩ := ProgrammedSwitch.physical read
  let b : Circuit (homPorts S T) (T.controlled.tensor H) T.controlled {s} :=
    ((Circuit.once _ s R).pre (X := T.controlled.tensor H) pre).post
      (Z := T.controlled) post
  have hd : Disjoint Ω {s} := Finset.disjoint_singleton_right.mpr fun ht => by
    simpa [hs] using h s ht
  refine ⟨(attach p).seq b hd,ordered_seq _ _ hd h (by simp [hs]),?_⟩
  intro A B
  rw [← hw]
  apply Wires.channel_eq_of_map_eq
  rw [process_map,Circuit.run_seq,attach_run p h]
  unfold b
  rw [Circuit.run_post,Circuit.run_pre,Circuit.run_once]
  rw [show fill a A B s = B.map by simp [fill,hs]]
  rfl

theorem programmed [Fintype S] (U : Channel Unit (TensorPower T q × R₀))
    (V : Channel (TensorPower T q × R₀) H) (read : Channel (T × H) T)
    (h : ∀ A B : Channel T T,
      CompleteBound (qSwitch (Program.decode read
        ((V.comp (((A.tensorPower q).prod (Channel.idChannel R₀)).comp U)).applyState
          State.unit)) B) (qSwitch A B) ε)
    (hd : Ω.card = q) (hu : ∀ t ∈ Ω, a t = true) (hs : a s = false)
    (hm : Ω ∪ {s} = Finset.univ) :
    ∃ c : Machine S T Finset.univ, Prescribed a c ∧ Simulates a c 0 ε := by
  obtain ⟨c,hc⟩ := Circuit.batch_size T Ω q hd
  let p : Prep T H Ω := ((c.withMemory R₀).pre (X := .of Unit) U).post (Z := H) V
  obtain ⟨C,hC,hC'⟩ := physical p read hu hs
  refine ⟨C.castSlots hm,ordered_cast hC hm,?_⟩
  intro A B
  have he : p.channel (fun _ => A) =
      V.comp (((A.tensorPower q).prod (Channel.idChannel R₀)).comp U) := by
    apply Wires.channel_eq_of_map_eq
    change p.run (fun _ => A.map) = _
    unfold p
    rw [Circuit.run_post,Circuit.run_pre,Circuit.run_withMemory,hc]
    rfl
  have he' : process a (C.castSlots hm) A B = process a C A B := by
    apply Wires.channel_eq_of_map_eq
    rw [process_map,process_map,run_castSlots]
  rw [he',hC',he]
  exact h A B

end QuantumSwitch.Accuracy.Blocks
