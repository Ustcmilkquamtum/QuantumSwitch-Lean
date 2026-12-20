import Paper.Exact.Binary
import Paper.Exact.PairChannel

/-!
# Corollary S2.8. Any number of labels

For r = n + 2, the labels are the two distinguished labels and n others.
Counts are arbitrary and may all be zero. The space of control basis
labels is the entire permutation group.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Paper.Orders

variable {n : ℕ} {T : Register}

abbrev PairSlots (K : Label n → ℕ) := Slots (K (first n)) (K (second n))
abbrev AllSlots (K : Label n → ℕ) := PairSlots K ⊕ (Σ i : Fin n, Fin (K (other i)))
abbrev AllControl (T : Register) (n : ℕ) := Register.of (Control n × T)
abbrev Simulator (T : Register) (K : Label n → ℕ) :=
  Circuit (Circuit.homPorts (AllSlots K) T) (AllControl T n) (AllControl T n) Finset.univ

variable {K : Label n → ℕ}

def label : AllSlots K → Label n
  | .inl (.inl _) => first n
  | .inl (.inr _) => second n
  | .inr i => other i.1

def Exact [Nonempty T] (c : Simulator T K) : Prop :=
  ∀ A : Label n → Channel T T, c.run (fun s => (A (label s)).map) =
    ((labels n).manySwitch A).map

theorem toPair [Nonempty T] {c : Simulator T K} (h : Exact c) :
    ∃ d : SwitchCircuit T (K (first n)) (K (second n)), d.Exact := by
  let e : PairSlots K ↪ AllSlots K := Function.Embedding.inl
  obtain ⟨d,hd⟩ := c.extract_named e (Finset.subset_univ _) (fun _ => Channel.idChannel T)
  refine ⟨(d.pre (X := T.controlled) (encodeControl n T)).post (Z := T.controlled)
    (decodeControl n T), ?_⟩
  intro A B
  let U : AllSlots K → MatrixMap T T := fun s => (channelPair A B (label s)).map
  have he : d.run (fun s => (Sum.elim (fun _ => A) (fun _ => B) s).map) =
      ((labels n).manySwitch (channelPair A B)).map := by
    refine Eq.trans ?_ ((hd U).trans (Eq.trans ?_ (h (channelPair A B))))
    · apply Circuit.run_congr
      rintro (i|j) _ <;> rfl
    · apply Circuit.run_congr
      rintro (s|s) _
      · have hs : Sum.inl s ∈ Finset.univ.map e := Finset.mem_map.mpr ⟨s, Finset.mem_univ _, rfl⟩
        exact ite_eq_left hs
      · split <;> rfl
  unfold SwitchCircuit.output Circuit.channel
  dsimp only
  rw [Circuit.run_post, Circuit.run_pre, he]
  exact congrArg Channel.map (recover_pair n A B)

/-- The complete switch on n + 2 inputs, in dimension d ≥ 2, cannot
be simulated at any finite allocation K. -/
theorem no_exact_many {d : ℕ} (hd : 2 ≤ d) [Nonempty (Fin d)]
    (K : Label n → ℕ) (c : Simulator (.dim d) K) : ¬ Exact c := by
  intro h
  obtain ⟨q,hq⟩ := toPair h
  exact QuantumSwitch.Paper.Exact.no_exact_switch hd q hq

/-- Form with the number of labels left as an arbitrary integer r ≥ 2. -/
theorem no_exact_r {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) :
    letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    Fintype.card (Label (r-2)) = r ∧
      ∀ (K : Label (r-2) → ℕ) (c : Simulator (.dim d) K), ¬ Exact c := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  exact ⟨(label_count _).trans (Nat.sub_add_cancel hr), no_exact_many hd⟩

end QuantumSwitch.Paper.Orders
