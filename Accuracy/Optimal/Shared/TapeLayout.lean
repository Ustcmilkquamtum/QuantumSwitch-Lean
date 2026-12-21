import Accuracy.Optimal.Shared.ColumnInterp
import Accuracy.Optimal.Shared.Split
import Accuracy.Optimal.Moments.ColumnCut

/-!
# Coordinates adapted to the occupied tape sites

For a mask with n occupied sites, two words store the X indices and
the remaining data. Empty records do not contribute to either word.
-/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.TapeLayout
open Lower Lower.Frame Moments ColumnSite

variable {k q : ℕ}

abbrev Mask (q : ℕ) := Finset (Fin q)
abbrev Cell (k : ℕ) (s : Mask q) := Sectors s.card (Fin k) (Data k)

def inject (s : Mask q) (p : Cell k s) : Tape k q :=
  fun i => if hi : i ∈ s then
    let j := (exists_inside hi).choose
    some ((p.2 j).1, p.1 j, (p.2 j).2) else none

@[simp] theorem inject_inside (s : Mask q) (p : Cell k s) (i : Fin s.card) :
    inject s p (inside s i) = some ((p.2 i).1, p.1 i, (p.2 i).2) := by
  rw [inject,dite_eq_left (inside_mem s i)]
  simp only [(inside s).injective (exists_inside (inside_mem s i)).choose_spec]

theorem inject_none {s : Mask q} (p : Cell k s) {i : Fin q} (hi : i ∉ s) :
    inject s p i = none := by
  rw [inject,dite_eq_right hi]

def support (x : Tape k q) : Mask q := Finset.univ.filter fun i => (x i).isSome

theorem mem_support {x : Tape k q} {i : Fin q} : i ∈ support x ↔ (x i).isSome := by
  simp [support]

theorem support_inject (s : Mask q) (p : Cell k s) : support (inject s p) = s := by
  ext i
  rw [mem_support]
  by_cases h : i ∈ s
  · obtain ⟨j,rfl⟩ := exists_inside h
    simp
  · simp [inject_none p h,h]

theorem injective : Function.Injective (fun x : Σ s : Mask q, Cell k s => inject x.1 x.2) := by
  rintro ⟨s,p⟩ ⟨t,z⟩ h
  change inject s p = inject t z at h
  have hs : s = t := by simpa only [support_inject] using congrArg support h
  subst t
  have he (i : Fin s.card) := congrFun h (inside s i)
  simp only [inject_inside,Option.some.injEq,Prod.mk.injEq] at he
  have hp : p = z := Prod.ext (funext fun i => (he i).2.1)
    (funext fun i => Prod.ext (he i).1 (he i).2.2)
  rw [hp]

theorem surjective : Function.Surjective
    (fun x : Σ s : Mask q, Cell k s => inject x.1 x.2) := by
  intro x
  let s := support x
  have hx (j : Fin s.card) : (x (inside s j)).isSome :=
    mem_support.mp (inside_mem _ _)
  let y := fun j => (x (inside s j)).get (hx j)
  let p : Cell k s := (fun j => (y j).2.1, fun j => ((y j).1,(y j).2.2))
  refine ⟨⟨s,p⟩,?_⟩
  change inject s p = x
  funext i
  by_cases h : i ∈ s
  · obtain ⟨j,rfl⟩ := exists_inside h
    rw [inject_inside]
    exact Option.some_get (hx j)
  · rw [inject_none p h]
    have hn : ¬ (x i).isSome := mt mem_support.mpr h
    cases hi : x i <;> simp_all only [Option.isSome_some,not_true_eq_false]

def layout (k q : ℕ) : (Σ s : Mask q, Cell k s) ≃ Tape k q :=
  Equiv.ofBijective _ ⟨injective,surjective⟩

theorem layout_apply (s : Mask q) (p : Cell k s) :
    layout k q ⟨s,p⟩ = inject s p := rfl

theorem layout_symm (s : Mask q) (p : Cell k s) :
    (layout k q).symm (inject s p) = ⟨s,p⟩ :=
  (layout k q).symm_apply_apply ⟨s,p⟩

end QuantumSwitch.Accuracy.Optimal.Shared.TapeLayout
