import QuantumSwitch.Circuits.Provider
import QuantumSwitch.Circuits.Kraus
import QuantumSwitch.QueryComplexity.Switch
import QuantumSwitch.Stinespring.Transfer

/-!
# Dilation query costs for a specified law, and the ABA reduction

The single B slot is reserved for an external tester. It does not belong
to the provider's inventory. Each ordinary A call is charged once, whether
made before or after the user receives the first output. The provider is
chosen before A, the intervening operation, and the input state.
-/

open QIT
noncomputable section
namespace QuantumSwitch

def aNames (q : ℕ) : Finset (Slots q 1) :=
  Finset.univ.map Function.Embedding.inl

abbrev bName (q : ℕ) : Slots q 1 := .inr 0

theorem aNames_iff {q : ℕ} {s : Slots q 1} :
    s ∈ aNames q ↔ ∃ i, s = .inl i := by
  rw [aNames, Finset.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,Finset.mem_univ _,rfl⟩

theorem names_disjoint (q : ℕ) : Disjoint (aNames q) {bName q} := by
  simp [Finset.disjoint_singleton_right, aNames_iff, bName]

theorem names_union (q : ℕ) : aNames q ∪ {bName q} = Finset.univ := by
  ext s
  rcases s with i|j
  · simp [aNames_iff]
  · rw [Subsingleton.elim j 0]
    simp [bName]

abbrev DilationCircuit (T E : Register) (q : ℕ) :=
  Provider (Circuit.homPorts (Slots q 1) T) T (T.tensor E) T (aNames q)

abbrev LawFamily (T E : Register) := ∀ A : Channel T T, DilationLaw A E

variable {T E : Register} {q : ℕ} {ε : ℝ}

namespace DilationCircuit

def output (c : DilationCircuit T E q) (A : Channel T T) (R P : Register)
    (M : Channel ((T × E) × R) (T × P)) : Channel (T × R) ((T × E) × P) :=
  c.joint (fun _ => A) R P M

/-- One circuit, one law per input channel, simultaneous guarantee for
all references and all joint interventions. -/
def Simulates (c : DilationCircuit T E q) (μ : LawFamily T E) (ε : ℝ) : Prop :=
  ∀ (A : Channel T T) (R P : Register) (M : Channel ((T × E) × R) (T × P)),
    JointErrorAt (μ A) M (output c A R P M) ε

/-- The intervention of the ABA circuit as a circuit containing exactly
the reserved B occurrence. -/
def tester (T E : Register) (q : ℕ) :
    Circuit (Circuit.homPorts (Slots q 1) T)
      ((T.tensor E).tensor T.controlled) (T.tensor (T.controlled.tensor E)) {bName q} :=
  ((Circuit.once _ (bName q) (T.controlled.tensor E)).pre
    (X := (T.tensor E).tensor T.controlled) (ABA.beforeB T E)).post
      (Z := T.tensor (T.controlled.tensor E)) (ABA.afterB T E)

def binary (T : Register) (q : ℕ) (A B : Channel T T) :
    Circuit.Boxes (Circuit.homPorts (Slots q 1) T) :=
  Sum.elim (fun _ => A) (fun _ => B)

theorem tester_run (q : ℕ) (A B : Channel T T) (E : Register) :
    (tester T E q).run (fun s => (binary T q A B s).map) = (ABA.intervene E B).map := by
  rw [tester, Circuit.run_post, Circuit.run_pre, Circuit.run_once]
  rfl

def toSwitch (c : DilationCircuit T E q) (φ : PureVector T) : SwitchCircuit T q 1 :=
  ((((c.interact (tester T E q) (names_disjoint q)).castSlots (names_union q)).pre
    (X := T.controlled) (ABA.prepare φ)).post (Z := T.controlled) (ABA.finish T E))

set_option maxHeartbeats 650000 in
theorem toSwitch_output (c : DilationCircuit T E q) (φ : PureVector T) (A B : Channel T T) :
    SwitchCircuit.output (toSwitch c φ) A B =
      (ABA.finish T E).comp
        ((output c A T.controlled (T.controlled.tensor E) (ABA.intervene E B)).comp
          (ABA.prepare φ)) := by
  have ha : ∀ s ∈ aNames q, binary T q A B s = A := by
    intro s hs
    obtain ⟨i,rfl⟩ := aNames_iff.mp hs
    rfl
  have he := c.implement_joint (tester T E q) (names_disjoint q)
    (A := binary T q A B) (B := fun _ => A) ha (tester_run q A B E)
  apply Wires.channel_eq_of_map_eq
  change (toSwitch c φ).run (fun s => (binary T q A B s).map) = _
  rw [toSwitch, Circuit.run_post, Circuit.run_pre, Circuit.run_castSlots]
  change (c.interact (tester T E q) (names_disjoint q)).run
    (fun s => (binary T q A B s).map) =
      (output c A T.controlled (T.controlled.tensor E) (ABA.intervene E B)).map at he
  rw [he]
  rfl

theorem Simulates.toSwitch {c : DilationCircuit T E q} {μ : LawFamily T E}
    (h : Simulates c μ ε) (φ : PureVector T) :
    SwitchCircuit.Simulates (DilationCircuit.toSwitch c φ) ε := by
  intro A B
  rw [toSwitch_output]
  exact ABA.transfer φ A B (μ A) _ ε (h A T.controlled (T.controlled.tensor E) (ABA.intervene E B))

end DilationCircuit

def DilationFeasible (T E : Register) (μ : LawFamily T E) (ε : ℝ) (q : ℕ) : Prop :=
  ∃ c : DilationCircuit T E q, DilationCircuit.Simulates c μ ε

def costFor (T E : Register) (μ : LawFamily T E) (ε : ℝ) : ℕ∞ :=
  minimumCost (DilationFeasible T E μ ε)

def basisVector (i : T) : PureVector T where
  amp j := if j = i then 1 else 0
  trace_rankOne_eq_one := by simp [Matrix.trace, rankOneMatrix_apply, apply_ite]

/-- This inequality does not use the Haar assumption. -/
theorem Qone_le_costFor_add_one [Nonempty T] (μ : LawFamily T E) (ε : ℝ) :
    Qone T ε ≤ costFor T E μ ε + 1 := by
  unfold Qone costFor
  rw [← Nat.cast_one (R := ℕ∞)]
  apply minimumCost_reduction
  rintro r ⟨c,hc⟩
  exact ⟨r,rfl,_,hc.toSwitch (basisVector (T := T) (Classical.arbitrary T))⟩

end QuantumSwitch
