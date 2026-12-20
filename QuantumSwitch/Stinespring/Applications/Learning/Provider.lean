import QuantumSwitch.Stinespring.Applications.Learning.Rank
import QuantumSwitch.Stinespring.Applications.Learning.Target
import QuantumSwitch.QueryComplexity.Provider
import QuantumSwitch.Circuits.Substitution
import QuantumSwitch.Channels.Hybrid

/-!
# The learning reduction with a rank promise

Only the subfamily N ⊗ id is needed for the reduction. Every named call
on the larger space is replaced by the corresponding call on the smaller
factor with an untouched memory. This preserves the query inventory and
permits arbitrary adaptive use of the enlarged channels.
-/

namespace QuantumSwitch.Learning

open QIT Matrix

noncomputable section

variable {T H E : Register} {q k : ℕ} {ε : ℝ}

/-- The hidden law is chosen before the tester, and need exist only on
the promised input family. -/
def Supplies (c : DilationCircuit T E q) (A : Channel T T) (ε : ℝ) : Prop :=
  ∃ μ : DilationLaw A E,
    ∀ (R P : Register) (M : Channel ((T × E) × R) (T × P)),
      JointErrorAt μ M (DilationCircuit.output c A R P M) ε

def RankPromised (c : DilationCircuit T E q) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Channel T T, (MatrixMap.choi A.map).rank ≤ k → Supplies c A ε

theorem Supplies.switch {c : DilationCircuit T E q} {A : Channel T T}
    (h : Supplies c A ε) (φ : PureVector T) (B : Channel T T) :
    CompleteBound (SwitchCircuit.output (DilationCircuit.toSwitch c φ) A B) (qSwitch A B) ε := by
  obtain ⟨μ,hμ⟩ := h
  rw [DilationCircuit.toSwitch_output]
  exact ABA.transfer φ A B μ _ ε
    (hμ T.controlled (T.controlled.tensor E) (ABA.intervene E B))

def replaceSlot (T H : Register) (q : ℕ) :
    Circuit.Replacement (Circuit.homPorts (Slots q 1) (T.tensor H))
      (Circuit.homPorts (Slots q 1) T) :=
  fun s => Circuit.once _ s H

def reduce (σ : State H) (c : SwitchCircuit (T.tensor H) q 1) : SwitchCircuit T q 1 :=
  ((c.substitute (replaceSlot T H q)).pre (X := T.controlled)
    (addTarget T σ)).post (Z := T.controlled) (dropTarget T H)

theorem reduce_output (σ : State H) (c : SwitchCircuit (T.tensor H) q 1) (A B : Channel T T) :
    SwitchCircuit.output (reduce (T := T) (H := H) σ c) A B =
      (dropTarget T H).comp
        ((SwitchCircuit.output c (A.prod (Channel.idChannel H))
          (B.prod (Channel.idChannel H))).comp (addTarget T σ)) := by
  let F := DilationCircuit.binary T q A B
  let G := DilationCircuit.binary (T.tensor H) q
    (A.prod (Channel.idChannel H)) (B.prod (Channel.idChannel H))
  have he : (fun s => (replaceSlot T H q s).run (fun i => (F i).map)) =
      (fun s => (G s).map) := by
    funext s
    rw [replaceSlot, Circuit.run_once]
    cases s <;> rfl
  apply Wires.channel_eq_of_map_eq
  change (reduce (T := T) (H := H) σ c).run (fun s => (F s).map) = _
  rw [reduce, Circuit.run_post, Circuit.run_pre, Circuit.run_substitute, he]
  rfl

theorem reduced_simulation (c : DilationCircuit (T.tensor H) E q)
    (h : ∀ N : Channel T T, Supplies c (N.prod (Channel.idChannel H)) ε)
    (σ : State H) (φ : PureVector (T × H)) :
    SwitchCircuit.Simulates (reduce (T := T) (H := H) σ (DilationCircuit.toSwitch c φ)) ε := by
  intro A B
  rw [reduce_output]
  have he := (((h A).switch φ (B.prod (Channel.idChannel H))).pre (addTarget T σ)).post
    (dropTarget T H)
  rw [recover_switch] at he
  exact he

theorem reduced_exists [Nonempty T] [Nonempty H] {c : DilationCircuit (T.tensor H) E q}
    (h : ∀ N : Channel T T, Supplies c (N.prod (Channel.idChannel H)) ε) :
    ∃ s : SwitchCircuit T q 1, s.Simulates ε := by
  let i : T := Classical.arbitrary T
  let j : H := Classical.arbitrary H
  exact ⟨_, reduced_simulation (T := T) (H := H) c h
    (basisVector (T := H) j).state (basisVector (T := T.tensor H) (i,j))⟩

theorem promised_switch [Nonempty T] [Nonempty H] {c : DilationCircuit (T.tensor H) E q}
    (h : RankPromised c k ε) (hk : Fintype.card T ^ 2 ≤ k) :
    ∃ s : SwitchCircuit T q 1, s.Simulates ε := by
  apply reduced_exists (T := T) (H := H) (c := c)
  intro N
  apply h
  rw [identity_rank]
  exact (rank_le N).trans hk

theorem cost_reduction [Nonempty T] [Nonempty H] {c : DilationCircuit (T.tensor H) E q}
    (h : RankPromised c k ε) (hk : Fintype.card T ^ 2 ≤ k) :
    Q T ε ≤ (↑(q+1 : ℕ) : ℕ∞) := by
  obtain ⟨s,hs⟩ := promised_switch (T := T) (H := H) h hk
  exact (Q_le_Qone T ε).trans (minimumCost_le (show OneFeasible T ε (q+1) from
    ⟨q,rfl,s,hs⟩))

end

end QuantumSwitch.Learning
