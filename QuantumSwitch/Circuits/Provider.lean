import QuantumSwitch.Circuits.Memory
import QuantumSwitch.Stinespring.Program

/-!
# Two successive outputs with one intervening user operation

A provider is a single adaptive circuit with one handoff to the user on
each complete history. The first stage can make any number of its calls,
as decided by its classical outcomes. At the handoff it emits W and keeps
a private register H. The continuation consumes the new T input and H.
The type of H and the unused inventory may depend on the history.

The user may act on W together with an arbitrary R, returning T and a
new memory P. The provider never accesses R or P. We compile the joint
experiment to a circuit. In particular the intervention can itself be a
circuit using disjoint named slots.
-/

open QIT
noncomputable section
namespace QuantumSwitch

inductive Provider {S : Type} [DecidableEq S] (p : S → Ports) (T W : Register) :
    Register → Finset S → Type 1 where
  | handoff {X : Register} {Ω : Finset S} (H : Register) (D : Channel X (W × H))
      (next : Circuit p (T.tensor H) W Ω) : Provider p T W X Ω
  | query {Ω : Finset S} (s : S) (unused : s ∉ Ω) (K : Register)
      (next : Provider p T W ((p s).output.tensor K) Ω) :
      Provider p T W ((p s).input.tensor K) (insert s Ω)
  | branch {X : Register} {Ω : Finset S} {ι : Type} [Fintype ι] {Z : ι → Register}
      (M : Instrument X Z) (next : ∀ i, Provider p T W (Z i) Ω) : Provider p T W X Ω

namespace Provider

variable {S : Type} [DecidableEq S] {p : S → Ports} {T W X R P : Register}
  {Ω Δ : Finset S}

def between (H : Register) (M : Circuit p (W.tensor R) (T.tensor P) Δ) :
    Circuit p ((W.tensor H).tensor R) ((T.tensor H).tensor P) Δ :=
  ((M.withMemory H).pre (X := (W.tensor H).tensor R)
    (Channel.reindex (Program.exchangeRight W H R))).post (Z := (T.tensor H).tensor P)
      (Channel.reindex (Program.exchangeRight T P H))

theorem run_between (H : Register) (M : Circuit p (W.tensor R) (T.tensor P) Δ)
    (A : Circuit.Filling p) :
    (between H M).run A =
      (Channel.reindex (Program.exchangeRight T P H)).map.comp
        ((Circuit.extend H (M.run A)).comp
          (Channel.reindex (Program.exchangeRight W H R)).map) := by
  rw [between, Circuit.run_post, Circuit.run_pre, Circuit.run_withMemory]

def interact {X : Register} {Ω : Finset S} (c : Provider p T W X Ω)
    (M : Circuit p (W.tensor R) (T.tensor P) Δ) (h : Disjoint Ω Δ) :
    Circuit p (X.tensor R) (W.tensor P) (Ω ∪ Δ) :=
  match c with
  | @handoff _ _ _ _ _ X Ω H D next =>
    ((((between H M).seq (next.withMemory P) h.symm).castSlots (Finset.union_comm Δ Ω)).pre
      (X := X.tensor R) (D.prod (Channel.idChannel R)))
  | query s hs K next =>
    ((Circuit.query s
      (fun e => (Finset.mem_union.mp e).elim hs (Finset.disjoint_insert_left.mp h).1) (K.tensor R)
      ((next.interact M (Finset.disjoint_insert_left.mp h).2).pre
        (X := (p s).output.tensor (K.tensor R))
        (Channel.reindex (Equiv.prodAssoc (p s).output K R).symm))).pre
        (X := ((p s).input.tensor K).tensor R)
        (Channel.reindex (Equiv.prodAssoc (p s).input K R))).castSlots
          (Finset.insert_union _ _ _).symm
  | branch L next => .branch (Circuit.extendInstrument L R) (fun i => (next i).interact M h)

/-- The implemented map is invariant under replacing the tester by any
other implementation of the same map. Neither the tester's inventory
nor the unused parts of a filling can affect the result. -/
theorem interact_congr {Δ' : Finset S} (c : Provider p T W X Ω)
    (M : Circuit p (W.tensor R) (T.tensor P) Δ)
    (N : Circuit p (W.tensor R) (T.tensor P) Δ') (h : Disjoint Ω Δ) (h' : Disjoint Ω Δ')
    {A B : Circuit.Filling p} (ha : ∀ s ∈ Ω, A s = B s) (he : M.run A = N.run B) :
    (c.interact M h).run A = (c.interact N h').run B := by
  induction c with
  | handoff H D next =>
    simp only [interact, Circuit.run_pre, Circuit.run_castSlots, Circuit.run_seq,
      run_between, Circuit.run_withMemory, next.run_congr ha, he]
  | query s hs K next ih =>
    have hnext := ih (Finset.disjoint_insert_left.mp h).2 (Finset.disjoint_insert_left.mp h').2
      (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    simp only [interact, Circuit.run_castSlots, Circuit.run_pre, Circuit.run, hnext,
      ha s (Finset.mem_insert_self _ _)]
  | branch L next ih =>
    rw [interact, interact, Circuit.run, Circuit.run]
    exact Finset.sum_congr rfl fun i _ => by rw [ih i h h' ha]

/-- The provider facing an arbitrary external intervention. -/
def joint (c : Provider p T W X Ω) (A : Circuit.Boxes p) (R P : Register)
    (M : Channel (W × R) (T × P)) : Channel (X × R) (W × P) :=
  (c.interact (R := R) (P := P) (.finish M) (by simp)).channel A

theorem implement_joint (c : Provider p T W X Ω)
    (M : Circuit p (W.tensor R) (T.tensor P) Δ) (h : Disjoint Ω Δ)
    {A B : Circuit.Boxes p} (ha : ∀ s ∈ Ω, A s = B s)
    {N : Channel (W × R) (T × P)} (he : M.run (fun i => (A i).map) = N.map) :
    ((c.interact M h).channel A).map = (c.joint B R P N).map :=
  c.interact_congr M (.finish N) h (by simp) (fun i hi => congrArg Channel.map (ha i hi)) he

end Provider
end QuantumSwitch
