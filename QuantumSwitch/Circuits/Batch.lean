import QuantumSwitch.Circuits.Kraus
import QuantumSwitch.Circuits.Memory

/-! # Realizing a tensor power with exactly the prescribed names -/

open QIT
noncomputable section
namespace QuantumSwitch.Circuit

variable {T X Y : Register} {S : Type} [DecidableEq S] {p : S → Ports} {Ω : Finset S}

/-- An extra register on the left instead of the right. -/
def onRight (c : Circuit p X Y Ω) (R : Register) : Circuit p (R.tensor X) (R.tensor Y) Ω :=
  ((c.withMemory R).pre (X := R.tensor X) (Channel.reindex (Equiv.prodComm R X))).post
    (Z := R.tensor Y) (Channel.reindex (Equiv.prodComm Y R))

theorem run_onRight (c : Circuit p X Y Ω) (R : Register) (A : Filling p) :
    (c.onRight R).run A = MatrixMap.kron (Channel.idChannel R).map (c.run A) := by
  rw [onRight, run_post, run_pre, run_withMemory]
  apply LinearMap.ext
  intro ρ
  ext x y
  rw [LinearMap.comp_apply, reindex_entry, LinearMap.comp_apply, extend_apply,
    MatrixMap.kron_idChannel_left_apply_slice]
  have h : cut ((Channel.reindex (Equiv.prodComm R X)).map ρ) x.1 y.1 =
      ρ.submatrix (Prod.mk x.1) (Prod.mk y.1) := by
    ext i j
    rw [cut, Matrix.of_apply, reindex_entry]
    rfl
  change c.run A (cut _ x.1 y.1) x.2 y.2 = _
  rw [h]
  rfl

theorem separate {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : MatrixMap a a) (B : MatrixMap b b) :
    (MatrixMap.kron (Channel.idChannel a).map B).comp (extend b A) = MatrixMap.kron A B := by
  apply LinearMap.ext
  intro ρ
  rw [LinearMap.comp_apply, extend, MatrixMap.kron_comp_apply, left_id, right_id]

abbrev power (T : Register) (n : ℕ) : Register := Register.of (TensorPower T n)

/-- An explicit serial implementation with the other inputs kept in memory.
Every name is queried once. The order in this construction is input independent. -/
theorem batch (T : Register) (Ω : Finset S) :
    ∃ c : Circuit (homPorts S T) (power T Ω.card) (power T Ω.card) Ω,
      ∀ A : Channel T T, c.run (fun _ => A.map) = (A.tensorPower Ω.card).map := by
  induction Ω using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty]
    exact ⟨.finish Channel.unit, fun _ => rfl⟩
  | @insert s Ω h ih =>
    rw [Finset.card_insert_of_notMem h]
    obtain ⟨c,hc⟩ := ih
    refine ⟨.query s h (power T Ω.card) (c.onRight T), fun A => ?_⟩
    change ((c.onRight T).run (fun _ => A.map)).comp (extend (power T Ω.card) A.map) =
      MatrixMap.kron A.map (A.tensorPower Ω.card).map
    rw [run_onRight, hc]
    exact separate A.map (A.tensorPower Ω.card).map

theorem batch_size (T : Register) (Ω : Finset S) (r : ℕ) (h : Ω.card = r) :
    ∃ c : Circuit (homPorts S T) (power T r) (power T r) Ω,
      ∀ A : Channel T T, c.run (fun _ => A.map) = (A.tensorPower r).map := by
  subst r
  exact batch T Ω

end QuantumSwitch.Circuit
