import QuantumSwitch.Circuits.CombPad
import QuantumSwitch.QueryComplexity.Switch

/-!
# From finite adaptive circuits to a fixed alternating pure comb

For a circuit with at most q remaining named queries, allocate q rounds
containing one A slot followed by one B slot. Use exactly one slot of the
next round on each real query and discard the other. A complete branch
can consume any remaining rounds with dummy inputs. Instruments steer
orthogonal memory sectors in a single comb, independently of both channels.
-/

open QIT
noncomputable section
namespace QuantumSwitch

variable {T X Y R : Register} {n q : ℕ}

namespace Comb

def alternating (A B : Channel T T) (j : Fin n) : Channel T T :=
  if j.val % 2 = 0 then A else B

@[simp] theorem alternating_zero (A B : Channel T T) :
    alternating A B (0 : Fin (n+1)) = A := by simp [alternating]

@[simp] theorem alternating_one (A B : Channel T T) :
    alternating A B (Fin.succ (0 : Fin (n+1))) = B := by simp [alternating]

@[simp] theorem alternating_pair (A B : Channel T T) (j : Fin n) :
    alternating A B j.succ.succ = alternating A B j := by
  simp only [alternating, Fin.val_succ]
  split_ifs <;> first | rfl | omega

private theorem many_dummy (D : Channel X Y) (t : T) (n : ℕ) :
    ∃ b : Comb T X Y n, ∀ A : Fin n → Channel T T, b.run (fun j => (A j).map) = D.map := by
  induction n with
  | zero =>
    obtain ⟨b,hb⟩ := exists_terminal T D
    exact ⟨b, fun _ => hb _⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hd⟩ := b.dummy t
    exact ⟨d, fun A => (hd A).trans (hb (fun j => A j.succ))⟩

private theorem one_round (c : Comb T (T.tensor R) Y n) (t : T) (a : Bool) :
    ∃ b : Comb T (T.tensor R) Y (n+2), ∀ A B : Channel T T,
      b.run (fun j => (alternating A B j).map) =
        (c.run (fun j => (alternating A B j).map)).comp
          (MatrixMap.kron (if a then A.map else B.map) (Channel.idChannel R).map) := by
  cases a with
  | true =>
    obtain ⟨d,hd⟩ := c.dummy t
    refine ⟨d.query, ?_⟩
    intro A B
    rw [run_query, hd (fun j => alternating A B j.succ)]
    simp only [alternating_pair, alternating_zero, ite_true]
  | false =>
    obtain ⟨d,hd⟩ := c.query.dummy t
    refine ⟨d, ?_⟩
    intro A B
    rw [hd (alternating A B), run_query]
    simp only [alternating_pair, alternating_one, Bool.false_eq_true, ite_false]

end Comb

open Comb

theorem Circuit.schedule {S : Type} [DecidableEq S] {Ω : Finset S}
    (c : Circuit (homPorts S T) X Y Ω) (label : S → Bool)
    (t : T) (q : ℕ) (h : Ω.card ≤ q) :
    ∃ b : Comb T X Y (2*q), ∀ A B : Channel T T,
      b.run (fun j => (alternating A B j).map) =
        c.run (fun s => if label s then A.map else B.map) := by
  induction c generalizing q with
  | finish D =>
    obtain ⟨b,hb⟩ := many_dummy D t (2*q)
    exact ⟨b, fun A B => hb (alternating A B)⟩
  | @query Y Ω s hs R next ih =>
    rw [Finset.card_insert_of_notMem hs] at h
    cases q with
    | zero => omega
    | succ q =>
      obtain ⟨c',hc'⟩ := ih q (by omega)
      obtain ⟨b,hb⟩ := one_round c' t (label s)
      refine ⟨b, ?_⟩
      intro A B
      refine (hb A B).trans ?_
      rw [hc' A B, Circuit.run]
  | branch M next ih =>
    choose b hb using fun i => ih i q h
    obtain ⟨d,hd⟩ := merge_instrument M b
    refine ⟨d, ?_⟩
    intro A B
    apply LinearMap.ext
    intro ρ
    rw [hd (alternating A B), Circuit.run, LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, hb]

/-- A single purified fixed schedule for the entire family of physical
channel pairs. The alternating list has q occurrences of each label. -/
theorem SwitchCircuit.schedule {M N : ℕ} (c : SwitchCircuit T M N)
    (t : T) (hq : M + N ≤ q) :
    ∃ b : Comb T T.controlled T.controlled (2*q), ∀ A B : Channel T T,
      b.run (fun j => (alternating A B j).map) = (c.output A B).map := by
  let label : Slots M N → Bool := Sum.elim (fun _ => true) (fun _ => false)
  obtain ⟨b,hb⟩ := Circuit.schedule (T := T) c label t q (by simpa [Slots] using hq)
  refine ⟨b, ?_⟩
  intro A B
  rw [hb]
  apply Circuit.run_congr
  intro i _
  cases i <;> simp [label]

end QuantumSwitch
