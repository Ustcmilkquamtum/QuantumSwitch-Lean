import Accuracy.TwoSidedCorrection.QueryBlocks

/-!
# Fixed order of the two-sided circuit

The three lists are independent of the inputs. Their concatenation
orders every named occurrence, with no repeated or missing queries.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open QIT Routing Program Inventory

noncomputable section

variable {T X Y : Register} {m p q : ℕ}

def ThreeBlocks {T : Register} (m p q : ℕ) (c : SwitchCircuit T m (p+q)) : Prop :=
  ∃ a b d : List (Slots m (p+q)),
    a.toFinset = early m p q ∧ b.toFinset = middle m p q ∧ d.toFinset = late m p q ∧
    Follows c (a ++ b ++ d)

theorem chain_blocks
    {F : Channel T T → Channel (Fin 2 × T) X} {G : Channel T T → Channel X Y}
    {H : Channel T T → Channel Y (Fin 2 × T)}
    (hf : Realized T (early m p q) T.controlled X F)
    (hg : Realized T (middle m p q) X Y G)
    (hh : Realized T (late m p q) Y T.controlled H) :
    ∃ c : SwitchCircuit T m (p+q), ThreeBlocks m p q c ∧
      ∀ A B : Channel T T, c.output A B = (H B).comp ((G A).comp (F B)) := by
  obtain ⟨a,u,hu,ha⟩ := hf
  obtain ⟨b,v,hv,hb⟩ := hg
  obtain ⟨d,w,hw,hd⟩ := hh
  let c : SwitchCircuit T m (p+q) := (((a.seq b (first_disjoint m p q)).seq d
    (last_disjoint m p q)).castSlots (covers m p q))
  refine ⟨c,⟨u,v,w,hu.inventory.1,hv.inventory.1,hw.inventory.1,?_⟩,fun A B => ?_⟩
  · exact ((hu.seq hv (first_disjoint m p q)).seq hw (last_disjoint m p q)).cast (covers m p q)
  apply Wires.channel_eq_of_map_eq
  change c.run (fill T m (p+q) A B) = _
  unfold c
  rw [Circuit.run_castSlots, Circuit.run_seq, Circuit.run_seq, run_early, run_middle, run_late,
    ha, hb, hd]
  rfl

theorem Realized.afterMemory {S : Type} [DecidableEq S] {Ω : Finset S}
    {F : Channel T T → Channel X Y} (h : Realized T Ω X Y F)
    (P M : Register) (V : Channel (Y × M) P) :
    Realized T Ω (X.tensor M) P (fun B => V.comp ((F B).prod (Channel.idChannel M))) := by
  obtain ⟨c,l,hl,hc⟩ := h
  refine ⟨(c.withMemory M).post (Z := P) V,l,?_,fun B => ?_⟩
  · apply Follows.post
    exact hl.memory M
  rw [Circuit.run_post, Circuit.run_withMemory, hc]
  rfl

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
theorem query_order {k n L : ℕ} [Nonempty T] (s : Setup T k n L) (E : Register) [Nonempty E] :
    ∃ c : SwitchCircuit T (k+1) (n+(n+1)), ThreeBlocks (k+1) n (n+1) c ∧
      ∀ A B : Channel T T,
        c.output A B = processArms s A B (Yoshida.batch E B (n+1)) := by
  let a := physicalArm s E
  have he := early_calls T (early (k+1) n (n+1)) n (early_card _ _ _)
  have hm := (ordinary_calls T (middle (k+1) n (n+1)) (k+1) (middle_card _ _ _)).surround
    (.of (Fin 2 × T × EarlyInput n T)) (T.tensor (.of (MemoryB k n T))) (.of (MemoryA k n T))
    (Channel.ofReferenceIsometry a.before) (Channel.ofReferenceIsometry a.between)
  have hl := (late_calls T E (late (k+1) n (n+1)) n (late_card _ _ _)).afterMemory
    T.controlled (.of (MemoryB k n T))
    ((discard k n T E).comp (Channel.ofReferenceIsometry a.after))
  obtain ⟨c,hc,h⟩ := chain_blocks he hm hl
  refine ⟨c,hc,fun A B => (h A B).trans ?_⟩
  apply Wires.channel_eq_of_map_eq
  rfl

end

end QuantumSwitch.Accuracy.TwoSided
