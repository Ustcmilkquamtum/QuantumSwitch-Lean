import Accuracy.Lower.Cross

/-!
# A common purification of an adaptive qubit-query circuit

Instrument outcomes live in disjoint sums. The private qubit at a query
is retained in a product with the rest of the history. No subsequent
operation touches it. The index type depends on the fixed Kraus choices,
but is independent of the oracle fillings and all perturbations.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower

open QIT Matrix QuantumSwitch.Circuit
open scoped Kronecker

variable {S : Type} [DecidableEq S]

abbrev Tree (X Y : Register) (Ω : Finset S) := Circuit (homPorts S Qubit) X Y Ω
abbrev Families (S : Type) := S → LocalFamily

/-- Kraus choices at known gates only. -/
inductive Plan : {X Y : Register} → {Ω : Finset S} → Tree X Y Ω → Type 1 where
  | finish {X Y : Register} (D : Channel X Y)
      (U : X × Y → Matrix Y X ℂ) (hu : D.map = MatrixMap.ofKraus U) :
      Plan (finish (p := homPorts S Qubit) D)
  | query {Y : Register} {Ω : Finset S} (s : S) (hs : s ∉ Ω) (R : Register)
      {next : Tree (Qubit.tensor R) Y Ω} (child : Plan next) :
      Plan (Circuit.query s hs R next)
  | branch {X Y : Register} {Ω : Finset S} {ι : Type} [Fintype ι] {Z : ι → Register}
      (M : Instrument X Z) {next : ∀ i, Tree (Z i) Y Ω}
      (U : ∀ i, X × Z i → Matrix (Z i) X ℂ) (hu : ∀ i, M.op i = MatrixMap.ofKraus (U i))
      (child : ∀ i, Plan (next i)) :
      Plan (Circuit.branch M next)

variable {X Y : Register} {Ω : Finset S} {c : Tree X Y Ω}

theorem has_plan (c : Tree X Y Ω) : Nonempty (Plan c) := by
  induction c with
  | finish D =>
    obtain ⟨U, hu⟩ := MatrixMap.exists_kraus_of_choi_psd D.map D.completelyPositive
    exact ⟨.finish D U hu⟩
  | query s hs R next ih => exact ⟨.query s hs R (Classical.choice ih)⟩
  | branch M next ih =>
    choose U hu using fun i => MatrixMap.exists_kraus_of_choi_psd (M.op i) (M.cp i)
    exact ⟨.branch M U hu (fun i => Classical.choice (ih i))⟩

theorem cross_flat {ι : Type} [Fintype ι] {H : ι → Type} [∀ i, Fintype (H i)]
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U V : (Σ i, H i) → Matrix B A ℂ) :
    cross U V = ∑ i, cross (fun k => U ⟨i,k⟩) (fun k => V ⟨i,k⟩) := by
  apply LinearMap.ext
  intro ρ
  simp only [cross_apply, Fintype.sum_sigma, LinearMap.sum_apply]

theorem cross_transport {A B C K L : Type} [Fintype K] [Fintype L]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {F G F' G' : K → Matrix C B ℂ} (D : L → Matrix B A ℂ)
    (h : cross F G = cross F' G') :
    cross (joinK F D) (joinK G D) = cross (joinK F' D) (joinK G' D) := by
  rw [cross_join, cross_join, h]

namespace Plan

open scoped Classical in
abbrev env {X Y : Register} {Ω : Finset S} {c : Tree X Y Ω} (t : Plan c) : Register :=
  match t with
  | @finish _ _ X Y _ _ _ => X.tensor Y
  | query _ _ _ child => child.env.tensor Qubit
  | @branch _ _ X _ _ _ _ Z _ _ _ _ child =>
    Register.of (Σ i, (child i).env.basis × (X × Z i))

def base {X Y : Register} {Ω : Finset S} {c : Tree X Y Ω} (t : Plan c) (W : Families S) : t.env → Matrix Y X ℂ :=
  match t with
  | finish _ U _ => U
  | query s _ R child => joinK (child.base W) (memory R (W s))
  | branch _ U _ child => fun k => joinK ((child k.1).base W) (U k.1) k.2

/-- Sum over a single mark at a name satisfying A. -/
def once {X Y : Register} {Ω : Finset S} {c : Tree X Y Ω} (t : Plan c) (A : S → Bool) (e : Bool) (W : Families S) :
    t.env → Matrix Y X ℂ :=
  match t with
  | finish _ _ _ => 0
  | query s _ R child =>
    if A s then
      joinK (child.once A e W) (memory R (W s)) +
        joinK (child.base W) (memory R (mark e (W s)))
    else joinK (child.once A e W) (memory R (W s))
  | branch _ U _ child => fun k => joinK ((child k.1).once A e W) (U k.1) k.2

/-- First mark at a name satisfying A, then at one not satisfying A.
These are physical times along a branch, independent of the input names. -/
def twice {X Y : Register} {Ω : Finset S} {c : Tree X Y Ω} (t : Plan c) (A : S → Bool) (e : Bool) (W : Families S) :
    t.env → Matrix Y X ℂ :=
  match t with
  | finish _ _ _ => 0
  | query s _ R child =>
    if A s then
      joinK (child.twice A e W) (memory R (W s)) +
        joinK (child.once (fun s => !A s) e W) (memory R (mark e (W s)))
    else joinK (child.twice A e W) (memory R (W s))
  | branch _ U _ child => fun k => joinK ((child k.1).twice A e W) (U k.1) k.2

theorem cross_base (t : Plan c) (W V : Families S) :
    cross (t.base W) (t.base V) = c.run (fun s => cross (W s) (V s)) := by
  induction t with
  | finish D U hu => rw [base, base, cross_self, ← hu]; rfl
  | query s hs R child ih =>
    rw [base, base, cross_join, cross_memory, ih, run]
  | branch M U hu child ih =>
    rw [base, base, cross_flat, run]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ih i, hu i]
    exact cross_join ((child i).base W) ((child i).base V) (U i) (U i)

theorem kraus (t : Plan c) (W : Families S) :
    c.run (fun s => MatrixMap.ofKraus (W s)) = MatrixMap.ofKraus (t.base W) :=
  (t.cross_base W W).symm

theorem move_once (t : Plan c) (A : S → Bool) (e : Bool) (W V : Families S) :
    cross (t.once A e W) (t.base V) = cross (t.base W) (t.once A (!e) V) := by
  induction t with
  | finish D U hu => simp [once, base]
  | query s hs R child ih =>
    cases h : A s <;> simp only [once, base, h, Bool.false_eq_true, ite_false, ite_true,
      cross_add_left, cross_add_right, cross_join, cross_memory, ih, cross_mark]
  | branch M U hu child ih =>
    rw [once, once, base, base, cross_flat, cross_flat]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    change cross (joinK ((child i).once A e W) (U i)) (joinK ((child i).base V) (U i)) =
      cross (joinK ((child i).base W) (U i)) (joinK ((child i).once A (!e) V) (U i))
    rw [cross_join, cross_join, ih i]

theorem move_twice (t : Plan c) (A : S → Bool) (e : Bool) (W V : Families S) :
    cross (t.twice A e W) (t.base V) = cross (t.base W) (t.twice A (!e) V) := by
  induction t with
  | finish D U hu => simp [twice, base]
  | query s hs R child ih =>
    cases h : A s <;> simp only [twice, base, h, Bool.false_eq_true, ite_false, ite_true,
      cross_add_left, cross_add_right, cross_join, cross_memory, ih, cross_mark]
    rw [child.move_once]
  | branch M U hu child ih =>
    rw [twice, twice, base, base, cross_flat, cross_flat]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    change cross (joinK ((child i).twice A e W) (U i)) (joinK ((child i).base V) (U i)) =
      cross (joinK ((child i).base W) (U i)) (joinK ((child i).twice A (!e) V) (U i))
    rw [cross_join, cross_join, ih i]

end Plan
end QuantumSwitch.Accuracy.Lower
