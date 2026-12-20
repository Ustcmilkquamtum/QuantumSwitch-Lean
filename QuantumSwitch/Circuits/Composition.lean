import QuantumSwitch.Circuits.Retention

/-! # Sequential composition with disjoint query names -/

open QIT
noncomputable section
namespace QuantumSwitch.Circuit

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X Y Z : Register} {Ω Δ : Finset S}

def seq {X Y : Register} {Ω : Finset S} (c : Circuit p X Y Ω)
    (d : Circuit p Y Z Δ) (h : Disjoint Ω Δ) : Circuit p X Z (Ω ∪ Δ) :=
  match c with
  | finish D => (d.pre (X := _) D).castSlots (Finset.empty_union _).symm
  | query s hs R next =>
    (query s (fun e => (Finset.mem_union.mp e).elim hs (Finset.disjoint_insert_left.mp h).1)
      R (next.seq d (Finset.disjoint_insert_left.mp h).2)).castSlots (Finset.insert_union _ _ _).symm
  | branch M next => branch M (fun i => (next i).seq d h)

@[simp] theorem run_seq (c : Circuit p X Y Ω) (d : Circuit p Y Z Δ)
    (h : Disjoint Ω Δ) (A : Filling p) :
    (c.seq d h).run A = (d.run A).comp (c.run A) := by
  induction c with
  | finish D => rw [seq, run_castSlots, run_pre, run]
  | query s hs R next ih => rw [seq, run_castSlots, run, run, ih]; rfl
  | branch M next ih =>
    rw [seq, run, run]
    apply LinearMap.ext
    intro ρ
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, ih]

/-- Evaluation of an identity channel on arbitrary matrices. -/
theorem id_apply {T : Type} [Fintype T] [DecidableEq T] (ρ : CMatrix T) :
    (Channel.idChannel T).map ρ = ρ := by simp [Channel.idChannel, MatrixMap.ofKraus]

theorem left_id {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (f : MatrixMap a b) :
    (Channel.idChannel b).map.comp f = f := LinearMap.ext fun _ => id_apply _

theorem right_id {a b : Type} [Fintype b] [DecidableEq b] [Fintype a] [DecidableEq a] (f : MatrixMap a b) :
    f.comp (Channel.idChannel a).map = f :=
  LinearMap.ext fun _ => congrArg f (id_apply _)

/-- One call, including a possibly nontrivial memory register. -/
def once (p : S → Ports) (s : S) (R : Register) :
    Circuit p ((p s).input.tensor R) ((p s).output.tensor R) {s} :=
  .query s (Finset.notMem_empty s) R (.finish (Channel.idChannel _))

@[simp] theorem run_once (s : S) (R : Register) (A : Filling p) :
    (once p s R).run A = MatrixMap.kron (A s) (Channel.idChannel R).map :=
  left_id _

end QuantumSwitch.Circuit
