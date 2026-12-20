import QuantumSwitch.Circuits.Named.Budget
import QuantumSwitch.Circuits.Named.Staged

/-!
# Per-history budgets for providers

Only unused ordinary queries are padded. The user always gets the first
output before being asked for the second input, and the user slot is
never duplicated.
-/

open QIT
noncomputable section
namespace QuantumSwitch

open Circuit JointReference

inductive BoundedProvider {S : Type} [DecidableEq S] (p : S → Ports) (T W : Register) :
    Register → Finset S → Type 1 where
  | handoff {X : Register} {Ω : Finset S} (H : Register) (D : Channel X (W × H))
      (next : Bounded p (T.tensor H) W Ω) : BoundedProvider p T W X Ω
  | query {Ω : Finset S} (s : S) (unused : s ∉ Ω) (K : Register)
      (next : BoundedProvider p T W ((p s).output.tensor K) Ω) :
      BoundedProvider p T W ((p s).input.tensor K) (insert s Ω)
  | branch {X : Register} {Ω : Finset S} {ι : Type} [Fintype ι] {Z : ι → Register}
      (M : Instrument X Z) (next : ∀ i, BoundedProvider p T W (Z i) Ω) :
      BoundedProvider p T W X Ω

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X T W : Register} {Ω : Finset S}

namespace BoundedProvider

def linear {X : Register} {Ω : Finset S} (c : BoundedProvider p T W X Ω)
    (A : Filling p) (R P : Register) (M : MatrixMap (W × R) (T × P)) :
    MatrixMap (X × R) (W × P) :=
  match c with
  | handoff H D next =>
    ((extend P (next.run A)).comp (intervene H M)).comp (extend R D.map)
  | query s _ K next => (next.linear A R P M).comp (extend R (extend K (A s)))
  | branch N next => ∑ i, ((next i).linear A R P M).comp (extend R (N.op i))

theorem complete (hp : ∀ s, Nonempty (p s).input) (c : BoundedProvider p T W X Ω) :
    ∃ d : Provider p T W X Ω, ∀ A : Filling p, (∀ s, MatrixMap.IsTracePreserving (A s)) →
      ∀ (R P : Register) (M : MatrixMap (W × R) (T × P)),
        d.linear A R P M = c.linear A R P M := by
  induction c with
  | handoff H D next =>
    obtain ⟨d,hd⟩ := next.complete hp
    exact ⟨.handoff H D d, fun A h R P M => by rw [linear,Provider.linear,hd A h]⟩
  | query s hs K next ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨.query s hs K d, fun A h R P M => by rw [linear,Provider.linear,hd A h]⟩
  | branch N next ih =>
    choose d hd using ih
    refine ⟨.branch N d,fun A h R P M => ?_⟩
    rw [linear,Provider.linear]
    exact Finset.sum_congr rfl fun i _ => by rw [hd i A h]

theorem complete_named (hp : ∀ s, Nonempty (p s).input) (c : BoundedProvider p T W X Ω) :
    ∃ d : StagedNamed p T W X Ω, ∀ A : Filling p,
      (∀ s, MatrixMap.IsTracePreserving (A s)) →
      ∀ (R P : Register) (M : MatrixMap (W × R) (T × P)),
        StagedNamed.connect d A R P M = c.linear A R P M := by
  obtain ⟨b,hb⟩ := complete hp c
  obtain ⟨d,hd⟩ := b.exists_named
  exact ⟨d,fun A h R P M => (hd A R P M).trans (hb A h R P M)⟩

end BoundedProvider

theorem Provider.as_bounded (c : Provider p T W X Ω) :
    ∃ d : BoundedProvider p T W X Ω, ∀ (A : Filling p) (R P : Register)
      (M : MatrixMap (W × R) (T × P)), d.linear A R P M = c.linear A R P M := by
  induction c with
  | handoff H D next =>
    obtain ⟨d,hd⟩ := next.as_bounded
    exact ⟨.handoff H D d,fun A R P M => by rw [linear,BoundedProvider.linear,hd A]⟩
  | query s hs K next ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨.query s hs K d,fun A R P M => by rw [linear,BoundedProvider.linear,hd A]⟩
  | branch N next ih =>
    choose d hd using ih
    refine ⟨.branch N d,fun A R P M => ?_⟩
    rw [linear,BoundedProvider.linear]
    exact Finset.sum_congr rfl fun i _ => by rw [hd]

end QuantumSwitch
