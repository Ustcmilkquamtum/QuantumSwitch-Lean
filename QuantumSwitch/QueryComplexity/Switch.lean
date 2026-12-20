import QuantumSwitch.QueryComplexity.Minimum
import QuantumSwitch.Circuits.Basic
import QuantumSwitch.Channels.Switch
import QuantumSwitch.Channels.CompleteBound

/-!
# Complete switch simulation, with arbitrary quantum memory and references

P S1.B–C and A (1)–(2). The order of quantifiers is essential. A single
finite circuit with fixed inventory must satisfy the guarantee simultaneously
for all input channels and reference states. One query to B is included in
the restricted cost.
-/

open QIT
noncomputable section
namespace QuantumSwitch

abbrev Slots (M N : ℕ) := Fin M ⊕ Fin N

abbrev SwitchCircuit (T : Register) (M N : ℕ) :=
  Circuit (fun _ : Slots M N => Ports.endomorphism T)
    (Register.controlled T) (Register.controlled T) Finset.univ

variable {T : Register} {M N : ℕ} {ε ε' : ℝ}

namespace SwitchCircuit

/-- Fill all occurrences of a label with the same memoryless channel. -/
def output (c : SwitchCircuit T M N) (A B : Channel T T) :
    Channel (Fin 2 × T) (Fin 2 × T) :=
  c.channel (Sum.elim (fun _ => A) (fun _ => B))

def Exact (c : SwitchCircuit T M N) : Prop :=
  ∀ A B : Channel T T, (output c A B).map = (qSwitch A B).map

def Simulates (c : SwitchCircuit T M N) (ε : ℝ) : Prop :=
  ∀ A B : Channel T T, CompleteBound (output c A B) (qSwitch A B) ε

theorem Simulates.mono {c : SwitchCircuit T M N} (h : Simulates c ε)
    (hle : ε ≤ ε') : Simulates c ε' :=
  fun A B => (h A B).mono hle

theorem Exact.reference {c : SwitchCircuit T M N} (h : Exact c)
    (A B : Channel T T) (S : Register) :
    ((output c A B).prod (Channel.idChannel S)).map =
      ((qSwitch A B).prod (Channel.idChannel S)).map := by
  change MatrixMap.kron (output c A B).map _ = MatrixMap.kron (qSwitch A B).map _
  rw [h A B]

end SwitchCircuit

/-- A q-query circuit with some allocation of the two labels. -/
def SwitchFeasible (T : Register) (ε : ℝ) (q : ℕ) : Prop :=
  ∃ M N : ℕ, M + N = q ∧ ∃ c : SwitchCircuit T M N, c.Simulates ε

def OneFeasible (T : Register) (ε : ℝ) (q : ℕ) : Prop :=
  ∃ M : ℕ, M + 1 = q ∧ ∃ c : SwitchCircuit T M 1, c.Simulates ε

def Q (T : Register) (ε : ℝ) : ℕ∞ := minimumCost (SwitchFeasible T ε)
def Qone (T : Register) (ε : ℝ) : ℕ∞ := minimumCost (OneFeasible T ε)

theorem Q_le_Qone (T : Register) (ε : ℝ) : Q T ε ≤ Qone T ε := by
  apply minimumCost_mono
  rintro q ⟨M,hm,c,hc⟩
  exact ⟨M,1,hm,c,hc⟩

theorem Q_antitone (T : Register) (h : ε ≤ ε') : Q T ε' ≤ Q T ε := by
  apply minimumCost_mono
  rintro q ⟨M,N,e,c,hc⟩
  exact ⟨M,N,e,c,hc.mono h⟩

theorem Qone_antitone (T : Register) (h : ε ≤ ε') : Qone T ε' ≤ Qone T ε := by
  apply minimumCost_mono
  rintro q ⟨M,e,c,hc⟩
  exact ⟨M,e,c,hc.mono h⟩

theorem SwitchCircuit.Simulates.cost {c : SwitchCircuit T M N} (h : c.Simulates ε) :
    Q T ε ≤ ((M + N : ℕ) : ℕ∞) :=
  minimumCost_le (P := SwitchFeasible T ε) ⟨M,N,rfl,c,h⟩

end QuantumSwitch
