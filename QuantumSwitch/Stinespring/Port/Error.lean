import QuantumSwitch.Stinespring.Port.Retrieval
import QuantumSwitch.Channels.Mixture
import QuantumSwitch.Channels.Carry

/-!
# Operational error of a port protocol

A mixture of the identity and a noise channel gives the same success
weight after retrieval, and also when switched with a second channel.
Only the receiver bank is acted on by ordinary channel queries.
-/

namespace QuantumSwitch.Port

open QIT Matrix Wires

noncomputable section

variable {T Z : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] {n : ℕ}
  {M : POVM (Fin n) (Sender T n)} {χ : State (Memory T T n)} {ε : ℝ}

def Accurate (M : POVM (Fin n) (Sender T n)) (χ : State (Memory T T n)) (ε : ℝ) : Prop :=
  ∃ (F : ℝ) (N : Channel T T), 0 ≤ F ∧ F ≤ 1 ∧ 1 - F ≤ ε ∧
    Mixture F (Program.decode (retrieve M T) χ) (Channel.idChannel T) N

theorem Accurate.process (h : Accurate M χ ε) (A : Channel T Z) :
    ∃ (F : ℝ) (N : Channel T T), 0 ≤ F ∧ F ≤ 1 ∧ 1 - F ≤ ε ∧
      Mixture F (Program.decode (retrieve M Z) ((onReceivers A n).applyState χ))
        A (A.comp N) := by
  obtain ⟨F,N,h₀,h₁,hε,h⟩ := h
  refine ⟨F,N,h₀,h₁,hε,?_⟩
  rw [retrieval]
  have he : A.comp (Channel.idChannel T) = A := by
    apply channel_eq_of_map_eq
    change A.map.comp (Channel.idChannel T).map = A.map
    rw [idChannel_map, LinearMap.comp_id]
  have hg := h.post A
  rw [he] at hg
  exact hg

theorem Accurate.retrieval (h : Accurate M χ ε) (A : Channel T Z) :
    CompleteBound (Program.decode (retrieve M Z) ((onReceivers A n).applyState χ)) A ε := by
  obtain ⟨_,_,_,h₁,hε,h⟩ := h.process A
  exact (h.complete h₁).mono hε

theorem Accurate.switch (h : Accurate M χ ε) (A B : Channel T T) :
    CompleteBound (qSwitch (Program.decode (retrieve M T) ((onReceivers A n).applyState χ)) B)
      (qSwitch A B) ε := by
  obtain ⟨_,_,_,h₁,hε,h⟩ := h.process A
  exact ((h.switch B).complete h₁).mono hε

def prepare (χ : State (Memory T T n)) : Channel Unit (TensorPower T n × Words n T) :=
  ((Words.pack T n).prod (Channel.idChannel (Words n T))).comp (stock χ)

def finish (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    Channel (TensorPower T n × Words n T) (Memory T T n) :=
  (Words.unpack T n).prod (Channel.idChannel (Words n T))

theorem prepared (χ : State (Memory T T n)) (A : Channel T T) :
    ((finish T n).comp
      (((A.tensorPower n).prod (Channel.idChannel (Words n T))).comp
        (prepare χ))).applyState State.unit = (onReceivers A n).applyState χ := by
  have he : (finish T n).comp
      (((A.tensorPower n).prod (Channel.idChannel (Words n T))).comp (prepare χ)) =
      (onReceivers A n).comp (stock χ) := by
    rw [onReceivers, Words.parallel, prod_id_comp, prod_id_comp]
    rfl
  rw [he, Channel.applyState_comp]
  have hs : (stock χ).applyState State.unit = χ := by
    apply State.ext
    change (stock χ).map State.unit.matrix = χ.matrix
    rw [show State.unit.matrix = 1 by ext ⟨⟩ ⟨⟩; simp [State.unit], stock_unit]
  rw [hs]

end

end QuantumSwitch.Port
