import QuantumSwitch.Circuits.Named.Normalize
import QuantumSwitch.Circuits.Named.Early

/-!
# A two-stage provider is a named-slot QC–CC with one user slot

The effective map below is defined directly from the normalized
controller by wiring the input and output indices of the user's memory.
It makes no assumptions on the user operation. In both directions the
same controller works for all ordinary slot fillings, all user memories
and all interventions.
-/

open QIT Matrix
noncomputable section
namespace QuantumSwitch

open Circuit Intervention

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {T W X : Register} {Ω : Finset S}

/-- A next-name instrument treats the handoff like any other remaining
name. Exactly one such name is present in the initial inventory. -/
abbrev StagedNamed (p : S → Ports) (T W X : Register) (Ω : Finset S) :=
  Named (ports p T W) X W Ω.insertNone

namespace StagedNamed

def connect (d : StagedNamed p T W X Ω)
    (A : Filling p) (R P : Register) (M : MatrixMap (W × R) (T × P)) :
    MatrixMap (X × R) (W × P) :=
  MatrixMap.ofChoiMatrix (Matrix.of fun x y =>
    MatrixMap.choi (d.run (plug A (block M x.1.2 y.1.2 x.2.2 y.2.2)))
      (x.1.1,x.2.1) (y.1.1,y.2.1))

theorem connect_eq (d : StagedNamed p T W X Ω)
    (A : Filling p) (R P : Register) (M : MatrixMap (W × R) (T × P))
    (L : MatrixMap (X × R) (W × P))
    (h : ∀ r s u v, d.run (plug A (block M r s u v)) = block L r s u v) :
    connect d A R P M = L := by
  apply MatrixMap.choi_inj
  rw [connect, MatrixMap.choi_ofChoiMatrix]
  ext ⟨⟨x,r⟩,t,u⟩ ⟨⟨y,s⟩,w,v⟩
  rw [Matrix.of_apply, h]
  simp only [MatrixMap.choi, block_entry, single_prod_eq_kronecker_single]
  rfl

def Same (d : StagedNamed p T W X Ω) (c : Provider p T W X Ω) : Prop :=
  ∀ (A : Filling p) (R P : Register) (M : MatrixMap (W × R) (T × P)),
    connect d A R P M = c.linear A R P M

theorem exists_provider (d : StagedNamed p T W X Ω) :
    ∃ c : Provider p T W X Ω, Same d c := by
  have e := Intervention.decode d.toCircuit Finset.none_mem_insertNone
  rw [Finset.eraseNone_insertNone] at e
  obtain ⟨c,hc⟩ := e
  exact ⟨c, fun A R P M => connect_eq d A R P M _ fun r s u v =>
    (d.run_toCircuit _).symm.trans (hc A R P M r s u v)⟩

theorem Same.channel {d : StagedNamed p T W X Ω} {c : Provider p T W X Ω}
    (h : Same d c) (A : Boxes p) (R P : Register) (M : Channel (W × R) (T × P)) :
    connect d (fun i => (A i).map) R P M.map = (c.joint A R P M).map :=
  (h _ _ _ _).trans (c.linear_joint A R P M)

theorem Same.reference {d : StagedNamed p T W X Ω} {c : Provider p T W X Ω}
    (h : Same d c) (A : Boxes p) (R P : Register) (M : Channel (W × R) (T × P))
    (Z : Type) [Fintype Z] [DecidableEq Z] :
    extend Z (connect d (fun i => (A i).map) R P M.map) =
      ((c.joint A R P M).prod (Channel.idChannel Z)).map := by
  rw [h.channel A R P M]
  rfl

end StagedNamed

theorem Provider.exists_named (c : Provider p T W X Ω) :
    ∃ d : StagedNamed p T W X Ω, StagedNamed.Same d c := by
  obtain ⟨b,hb⟩ := Intervention.compile c
  obtain ⟨d,hd⟩ := b.exists_named
  exact ⟨d, fun A R P M => StagedNamed.connect_eq d A R P M _ fun r s u v =>
    (hd _).trans (hb A R P M r s u v)⟩

theorem stagedNamed_iff_provider
    (f : Filling p → ∀ R P : Register,
      MatrixMap (W × R) (T × P) → MatrixMap (X × R) (W × P)) :
    (∃ d : StagedNamed p T W X Ω, ∀ A R P M, StagedNamed.connect d A R P M = f A R P M) ↔
      (∃ c : Provider p T W X Ω, ∀ A R P M, c.linear A R P M = f A R P M) := by
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨c,hc⟩ := StagedNamed.exists_provider d
    exact ⟨c,fun A R P M => (hc A R P M).symm.trans (hd A R P M)⟩
  · rintro ⟨c,hc⟩
    obtain ⟨d,hd⟩ := c.exists_named
    exact ⟨d,fun A R P M => (hd A R P M).trans (hc A R P M)⟩

end QuantumSwitch
