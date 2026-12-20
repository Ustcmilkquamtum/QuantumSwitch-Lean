import QuantumSwitch.QueryComplexity.Program
import QuantumSwitch.QueryComplexity.Dilation
import QuantumSwitch.Circuits.ProgrammedSwitch

/-!
# Stored programs for one B occurrence and for two successive dilations

The batch and the live slot use disjoint labelled query sets. A reference
entangled with the input is not part of either construction.
-/

open QIT
noncomputable section
namespace QuantumSwitch

variable {T H R₀ E : Register} {q : ℕ} {ε : ℝ}

theorem DilationCircuit.of_live (μ : LawFamily T E)
    (U : Channel T (TensorPower T q × R₀))
    (V : Channel (TensorPower T q × R₀) ((T × E) × H))
    (read : Channel (T × H) (T × E))
    (h : ∀ (A : Channel T T) (R P : Register) (N : Channel ((T × E) × R) (T × P)),
      JointErrorAt (μ A) N
        ((read.prod (Channel.idChannel P)).comp
          ((Program.between H N).comp
            ((V.comp (((A.tensorPower q).prod (Channel.idChannel R₀)).comp U)).prod
              (Channel.idChannel R)))) ε) :
    DilationFeasible T E μ ε q := by
  obtain ⟨c,hc⟩ := Circuit.batch_size T (aNames q) q (by simp [aNames])
  let p := (c.withMemory R₀).pre (X := T) U
  refine ⟨Provider.early (T := T) (W := T.tensor E) (H := H) p V read,?_⟩
  intro A R P N
  have he : p.channel (fun _ => A) = ((A.tensorPower q).prod (Channel.idChannel R₀)).comp U := by
    apply Wires.channel_eq_of_map_eq
    change p.run (fun _ => A.map) = _
    unfold p
    rw [Circuit.run_pre,Circuit.run_withMemory,hc]
    rfl
  rw [output, Provider.early_joint,he]
  exact h A R P N

namespace Stored

abbrev Preparation (T H : Register) (q : ℕ) :=
  Circuit (Circuit.homPorts (Slots q 1) T) (.of Unit) H (aNames q)

def attach (p : Preparation T H q) :
    Circuit (Circuit.homPorts (Slots q 1) T)
      T.controlled (T.controlled.tensor H) (aNames q) :=
  ((p.withMemory T.controlled).pre (X := T.controlled) (Program.prepare T.controlled)).post
    (Z := T.controlled.tensor H) (Channel.reindex (Equiv.prodComm H T.controlled))

theorem attach_run (p : Preparation T H q) (A B : Channel T T) :
    (attach p).run (fun s => (DilationCircuit.binary T q A B s).map) =
      (Program.append T.controlled ((p.channel (fun _ => A)).applyState State.unit)).map := by
  have he : p.run (fun s => (DilationCircuit.binary T q A B s).map) =
      p.run (fun _ => A.map) := by
    apply Circuit.run_congr
    intro s hs
    obtain ⟨i,rfl⟩ := aNames_iff.mp hs
    rfl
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

theorem physical (p : Preparation T H q) (read : Channel (T × H) T) :
    ∃ c : SwitchCircuit T q 1, ∀ A B : Channel T T,
      c.output A B = qSwitch (Program.decode read
        ((p.channel (fun _ => A)).applyState State.unit)) B := by
  obtain ⟨R,pre,post,h⟩ := ProgrammedSwitch.physical read
  let b : Circuit (Circuit.homPorts (Slots q 1) T) (T.controlled.tensor H)
      T.controlled {bName q} :=
    ((Circuit.once _ (bName q) R).pre (X := T.controlled.tensor H) pre).post
      (Z := T.controlled) post
  refine ⟨((attach p).seq b (names_disjoint q)).castSlots (names_union q),?_⟩
  intro A B
  rw [← h]
  apply Wires.channel_eq_of_map_eq
  change (((attach p).seq b (names_disjoint q)).castSlots (names_union q)).run
    (fun s => (DilationCircuit.binary T q A B s).map) = _
  rw [Circuit.run_castSlots,Circuit.run_seq,attach_run]
  unfold b
  rw [Circuit.run_post,Circuit.run_pre,Circuit.run_once]
  rfl

theorem of_program (U : Channel Unit (TensorPower T q × R₀))
    (V : Channel (TensorPower T q × R₀) H) (read : Channel (T × H) T)
    (h : ∀ A B : Channel T T,
      CompleteBound (qSwitch (Program.decode read
        ((V.comp (((A.tensorPower q).prod (Channel.idChannel R₀)).comp U)).applyState
          State.unit)) B) (qSwitch A B) ε) :
    OneFeasible T ε (q+1) := by
  obtain ⟨c,hc⟩ := Circuit.batch_size T (aNames q) q (by simp [aNames])
  let p : Preparation T H q :=
    ((c.withMemory R₀).pre (X := .of Unit) U).post (Z := H) V
  obtain ⟨C,hC⟩ := physical p read
  refine ⟨q,rfl,C,?_⟩
  intro A B
  have he : p.channel (fun _ => A) =
      V.comp (((A.tensorPower q).prod (Channel.idChannel R₀)).comp U) := by
    apply Wires.channel_eq_of_map_eq
    change p.run (fun _ => A.map) = _
    unfold p
    rw [Circuit.run_post,Circuit.run_pre,Circuit.run_withMemory,hc]
    rfl
  rw [hC,he]
  exact h A B

end Stored
end QuantumSwitch
