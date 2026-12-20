import Accuracy.Cut.Cost
import QuantumSwitch.Circuits.Provider

/-!
# Stopping an adaptive dilation provider at its first return

The user stores the first output, including all the environment, and sends
a waiting input to the second call. The stored output is the right factor
of the joint result. The prefix can have a different length and a different
memory on each classical history.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure.Direct
open Circuit Cut

variable {T W X H Y : Register} {S : Type} [DecidableEq S] {Ω : Finset S}

/-- The tester keeps every output and the provider sees no part of that register. -/
def wait (W T : Register) : Channel (W × T) (T × W) :=
  Channel.reindex (Equiv.prodComm W T)

structure Stage (T W X : Register) where
  memory : Register
  before : Prefix T X (W.tensor memory)
  later : Channel T T → Channel (T × memory) W

def suffix (L : Channel (T × H) W) : Channel ((W × H) × T) (W × W) :=
  (L.prod (Channel.idChannel W)).comp (Program.between H (wait W T))

def Stage.run (d : Stage T W X) (A : Channel T T) : MatrixMap (X × T) (W × W) :=
  (suffix (H := d.memory) (d.later A)).map.comp (extend T (d.before.run A.map))

def Stage.pre (d : Stage T W Y) (K : Matrix Y X ℂ) : Stage T W X :=
  ⟨d.memory, .pre K d.before, d.later⟩

def Stage.call (d : Stage T W (T.tensor H)) : Stage T W (T.tensor H) :=
  ⟨d.memory, .call d.before, d.later⟩

theorem Stage.run_pre (d : Stage T W Y) (K : Matrix Y X ℂ) (A : Channel T T) :
    (d.pre K).run A = (d.run A).comp (extend T (Comb.lift K)) := by
  rw [run, pre, Prefix.run, extend_comp]
  rfl

theorem Stage.run_call (d : Stage T W (T.tensor H)) (A : Channel T T) :
    d.call.run A = (d.run A).comp (extend T (extend H A.map)) := by
  rw [run, call, Prefix.run, extend_comp]
  rfl

def use (c : Provider (homPorts S T) T W X Ω) (A : Channel T T) :
    Channel (X × T) (W × W) :=
  c.joint (fun _ => A) T W (wait W T)

theorem use_handoff (D : Channel X (W × H))
    (c : Circuit (homPorts S T) (T.tensor H) W Ω) (A : Channel T T) :
    (use (.handoff H D c) A).map =
      (suffix (H := H) (c.channel (fun _ => A))).map.comp (extend T D.map) := by
  simp only [use, Provider.joint, Circuit.channel, Provider.interact, run_pre, run_castSlots,
    run_seq, Provider.run_between, run_withMemory, Circuit.run]
  rfl

theorem use_call (s : S) (hs : s ∉ Ω) (c : Provider (homPorts S T) T W (T.tensor H) Ω)
    (A : Channel T T) :
    (use (.query s hs H c) A).map = (use c A).map.comp (extend T (extend H A.map)) := by
  simp only [use, Provider.joint, Circuit.channel, Provider.interact, run_castSlots, run_pre,
    Circuit.run, extend_twice]
  rfl

theorem use_branch {ι : Type} [Fintype ι] {Z : ι → Register}
    (M : Instrument X Z) (c : ∀ i, Provider (homPorts S T) T W (Z i) Ω)
    (A : Channel T T) :
    (use (.branch M c) A).map = ∑ i, (use (c i) A).map.comp (extend T (M.op i)) := by
  simp only [use, Provider.joint, Circuit.channel, Provider.interact, Circuit.run]
  rfl

theorem lifted_sum {I : Type} [Fintype I] (K : I → Matrix Y X ℂ) :
    MatrixMap.ofKraus K = ∑ i, Comb.lift (K i) := by
  apply LinearMap.ext
  intro ρ
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (Comb.lift_apply (K i) ρ).symm

structure Stages (c : Provider (homPorts S T) T W X Ω)
    (J : Register) (D : J → Stage T W X) : Prop where
  le : ∀ j, (D j).before.len ≤ Ω.card
  total : ∀ A, (use c A).map = ∑ j, (D j).run A
  trace : ∀ A : Channel T T, ∀ ρ : CMatrix X, ∑ j, ((D j).before.run A.map ρ).trace = ρ.trace
  count : ∀ (A : Channel T T) (B : MatrixMap T T) (b : ℝ), 0 ≤ b → Rare (T := T) B b →
    ∀ ρ : CMatrix X, ρ.PosSemidef →
      ∑ j, ((D j).before.mark A.map B ρ).trace.re ≤ (Ω.card : ℝ) * b * ρ.trace.re

end QuantumSwitch.Accuracy.Erasure.Direct
