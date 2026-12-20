import Accuracy.Lower.Past.Joins
import Accuracy.Lower.Past.Stage
import Paper.Lower.Reverse.First

/-!
# The first successful reference test uses only the prefix
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower
open QuantumSwitch.Paper.Lower.Reverse (Wave survive first survive_next first_linear)

variable {k n : ℕ} {s : Fin n} {G : Type} {A B : Finset (Fin n)}

def surviveMap (k : ℕ) (s : Fin n) (A : Finset (Fin n)) :
    ℕ → Module.End ℂ (Head k s → ℂ)
  | 0 => LinearMap.id
  | m+1 => if h : m < n then
      if (⟨m,h⟩ : Fin n) ∈ A then surviveMap k s A m -
        (earlyAt k s ⟨m,h⟩).comp (surviveMap k s A m)
      else surviveMap k s A m
    else surviveMap k s A m

def hit (k : ℕ) (s : Fin n) (A : Finset (Fin n)) : Module.End ℂ (Head k s → ℂ) :=
  (earlyAt k s s).comp (surviveMap k s A s.val)

theorem hit_apply (u : Head k s → ℂ) :
    hit k s A u = first A (earlyAt k s) u s := by
  have hh (m : ℕ) : surviveMap k s A m u = survive A (earlyAt k s) u m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [surviveMap,survive]
      split
      · split <;> simp [ih]
      · exact ih
  rw [hit,LinearMap.comp_apply,hh]
  rfl

theorem hit_unit (hs : s ∈ A) (u : Head k s → ℂ) (a b : Fin k) :
    hit k s A (unitY s a b u) = unitY s a b (hit k s A u) := by
  rw [hit_apply,hit_apply]
  symm
  refine first_linear A _ _ ?_ u hs
  intro i _ v
  rw [earlyAt]
  split
  · exact unitY_early _ _ _ _
  · simp

theorem front_earlyAt (t : Back k G s) (i : Fin n) (hi : i ≤ s)
    (v : Wave n (Fin k) G) :
    front t (Reverse.P i v) = earlyAt k s i (front t v) := by
  rw [earlyAt,dite_eq_left hi]
  exact front_early t ⟨i,hi⟩ v

theorem front_hit (t : Back k G s) (v : Wave n (Fin k) G)
    (h : ∀ i : Fin n, i < s → (i ∈ A ↔ i ∈ B)) :
    front t (first A Reverse.P v s) = hit k s B (front t v) := by
  have hh (m : ℕ) (hm : m ≤ s.val) :
      front t (survive A Reverse.P v m) = survive B (earlyAt k s) (front t v) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      let i : Fin n := ⟨m,by omega⟩
      have hi : i < s := hm
      change front t (survive A Reverse.P v (i.val+1)) =
        survive B (earlyAt k s) (front t v) (i.val+1)
      rw [survive_next,survive_next]
      simp only [h i hi]
      have he : front t (survive A Reverse.P v i.val) =
          survive B (earlyAt k s) (front t v) i.val := ih (by omega)
      split
      · rw [map_sub,first,first,front_earlyAt t i hi.le,he]
      · exact he
  rw [hit_apply,first,first,front_earlyAt t s le_rfl,hh _ le_rfl]

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
