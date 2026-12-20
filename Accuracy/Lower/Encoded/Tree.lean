import Accuracy.Lower.Encoded.TapInstrument
import QuantumSwitch.Circuits.Single

/-! # The tunable query as a node of a deterministic QC–CC tree -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT

variable {S : Type} [DecidableEq S] {k : ℕ} {P : Probability}

abbrev Box (k : ℕ) := Channel (Code k) (Code k)
abbrev Driver (k : ℕ) (X Y : Register) (Ω : Finset S) :=
  Circuit (fun _ : S => Ports.endomorphism (Wire k)) X Y Ω

abbrev fill (F : S → Box k) : Circuit.Filling (fun _ : S => Ports.endomorphism (Wire k)) :=
  fun s => (F s).map

namespace Tap

variable {X H : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
    {Y : Register} (T : Tap P k X H) (hp : 0 < P.p) (hp' : P.p ≤ 1/4)
    (x : X) (l : Bit) (s : S) {Ω : Finset S} (hs : s ∉ Ω)
    (next : Bool → Driver k (.of X) Y Ω)

def node : Driver k (.of X) Y (insert s Ω) :=
  (Circuit.query s hs (.of H) (.branch (measurement (T.receive hp hp' l) x) next)).pre
    (X := .of X) (Channel.ofReferenceIsometry (T.prepare hp))

theorem run_node (F : S → Box k) (A : Active k) (he : F s = oracle P l A) (ρ : CMatrix X) :
    (T.node hp hp' x l s hs next).run (fill F) ρ =
      (next true).run (fill F) (T.branch A true ρ) +
      (next false).run (fill F) (T.branch A false ρ) := by
  rw [node,Circuit.run_pre,Circuit.run,Circuit.run,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.sum_apply,Fintype.sum_bool]
  have hh (b : Bool) :
      (measurement (T.receive hp hp' l) x).op b
        (MatrixMap.kron (fill F s) (Channel.idChannel H).map
          ((Channel.ofReferenceIsometry (T.prepare hp)).map ρ)) = T.branch A b ρ := by
    unfold fill
    rw [he]
    exact T.outcome hp hp' x l A b ρ
  simp only [LinearMap.comp_apply,hh]

end Tap

theorem pad (X : Register) (Ω : Finset S) (u : Code k) :
    ∃ d : Driver k X X Ω, ∀ (F : S → Box k) (ρ : CMatrix X), d.run (fill F) ρ = ρ := by
  induction Ω using Finset.induction_on with
  | empty =>
    exact ⟨.finish (Channel.idChannel X),fun _ ρ => Circuit.id_apply ρ⟩
  | @insert s Ω hs ih =>
    obtain ⟨d,hd⟩ := ih
    let c := d.pre (X := (Wire k).tensor X) (Channel.traceOutLeft (Code k) X)
    let a : Driver k ((Wire k).tensor X) X (insert s Ω) := .query s hs X c
    let τ := QIT.Classical.basisState u
    refine ⟨a.pre (X := X) (Circuit.insertDummy X τ),fun F ρ => ?_⟩
    rw [Circuit.run_pre,LinearMap.comp_apply]
    unfold a c
    rw [Circuit.run,Circuit.run_pre,LinearMap.comp_apply,LinearMap.comp_apply,hd]
    exact Circuit.dummy_return τ (F s).map (F s).tracePreserving ρ

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
