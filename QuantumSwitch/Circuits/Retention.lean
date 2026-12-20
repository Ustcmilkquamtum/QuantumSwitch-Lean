import QuantumSwitch.Circuits.Basic
import Mathlib.Data.Finset.Lattice.Lemmas

/-!
# Retaining part of an adaptive query circuit

For the named-slot construction in Proposition S2.1, the circuit may use
arbitrary, independent maps in its retained slots. All the classical branches
of the original instruments survive the operation of plugging fixed channels
into the other slots. In particular, deleting a query does not identify any
two classical histories.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Circuit

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X Y Z : Register} {Ω Ω' : Finset S}

def single (D : Channel X Y) : Instrument X (fun _ : Unit => Y) where
  op := fun _ => D.map
  cp := fun _ => D.completelyPositive
  total := by intro ρ; simp [D.tracePreserving ρ]

/-- Add fixed preprocessing without modifying the inventory. -/
def pre (c : Circuit p Y Z Ω) (D : Channel X Y) : Circuit p X Z Ω :=
  .branch (single (X := X) (Y := Y) D) (fun _ => c)

@[simp] theorem run_pre (c : Circuit p Y Z Ω) (D : Channel X Y) (A : Filling p) :
    (c.pre (X := X) D).run A = (c.run A).comp D.map := by
  simp [pre, run, single]

/-- Add fixed postprocessing at every terminal node. -/
def post {X Y : Register} {Ω : Finset S} (c : Circuit p X Y Ω) (D : Channel Y Z) : Circuit p X Z Ω :=
  match c with
  | finish E => finish (D.comp E)
  | query s h R next => query s h R (next.post D)
  | branch M next => branch M (fun i => (next i).post D)

@[simp] theorem run_post (c : Circuit p X Y Ω) (D : Channel Y Z) (A : Filling p) :
    (c.post (Z := Z) D).run A = D.map.comp (c.run A) := by
  induction c with
  | finish _ => rfl
  | query s h R next ih => rw [post, run, run, ih]; rfl
  | branch M next ih =>
    rw [post, run, run]
    apply LinearMap.ext
    intro ρ
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, ih]

def castSlots (c : Circuit p X Y Ω) (h : Ω = Ω') : Circuit p X Y Ω' :=
  h ▸ c

@[simp] theorem run_castSlots (c : Circuit p X Y Ω) (h : Ω = Ω') (A : Filling p) :
    (c.castSlots h).run A = c.run A := by
  subst Ω'
  rfl

/-- Keep exactly the slots in the intersection with K. Each dropped slot is
replaced by a fixed known channel, tensored with the original memory. -/
def retain {X Y : Register} {Ω : Finset S} (c : Circuit p X Y Ω) (K : Finset S) (D : Boxes p) :
    Circuit p X Y (Ω ∩ K) :=
  match c with
  | finish E => (finish E).castSlots (Finset.empty_inter K).symm
  | query s h R next =>
    if hs : s ∈ K then
      (query s (fun hm => h (Finset.mem_inter.mp hm).1) R (next.retain K D)).castSlots
        (Finset.insert_inter_of_mem hs).symm
    else
      ((next.retain K D).pre (X := (p s).input.tensor R)
        ((D s).prod (Channel.idChannel R))).castSlots (Finset.insert_inter_of_notMem hs).symm
  | branch M next => branch M (fun i => (next i).retain K D)

theorem run_retain (c : Circuit p X Y Ω) (K : Finset S) (D : Boxes p)
    (A : Filling p) :
    (c.retain K D).run A = c.run (fun s => if s ∈ K then A s else (D s).map) := by
  induction c with
  | finish E => rw [retain, run_castSlots]; rfl
  | query s h R next ih =>
    by_cases hs : s ∈ K
    · rw [retain, dite_eq_left hs, run_castSlots, run, run, ih, ite_eq_left hs]
    · rw [retain, dite_eq_right hs, run_castSlots, run_pre, run, ih, ite_eq_right hs]
      rfl
  | branch M next ih =>
    rw [retain, run, run]
    exact Finset.sum_congr rfl (fun i _ => by rw [ih i])

/-- S2.1, generalized to known CPTP fillings and to an empty retained set.
The equality is an equality of complete matrix maps, hence stable under
every identity extension. -/
theorem extraction {P F : Register} (c : Circuit p X Y Ω) (K : Finset S)
    (hK : K ⊆ Ω) (D : Boxes p) (E : Channel P X) (L : Channel Y F) :
    ∃ c' : Circuit p P F K, ∀ A : Filling p,
      c'.run A = L.map.comp ((c.run (fun s => if s ∈ K then A s else (D s).map)).comp E.map) := by
  refine ⟨(((c.retain K D).castSlots (Finset.inter_eq_right.mpr hK)).pre
    (X := P) E).post (Z := F) L, ?_⟩
  intro A
  rw [run_post, run_pre, run_castSlots, run_retain]

/-- Discarding named slots commutes with passing to an arbitrary reference. -/
theorem run_retain_reference (c : Circuit p X Y Ω) (K : Finset S) (D : Boxes p)
    (A : Filling p) (R : Register) :
    MatrixMap.kron ((c.retain K D).run A) (Channel.idChannel R).map =
      MatrixMap.kron (c.run (fun s => if s ∈ K then A s else (D s).map))
        (Channel.idChannel R).map := by rw [run_retain]

end QuantumSwitch.Circuit
