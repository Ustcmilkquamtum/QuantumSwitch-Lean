import Paper.Lower.Pattern.Pair
import Paper.Lower.Environment.Support

/-!
# Two replacements and the two selected matrix units
-/

namespace QuantumSwitch.Paper.Lower.Pattern

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Haar (BiPoly BiHom bvalue mixed)
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {T X L : Register} (c : Comb T X (L.tensor T) n)
  {p t : Fin n} (G : Family T (T × T) n)

theorem scale_first (p t : Fin n) (M : Fin n → CMatrix T)
    (D F : CMatrix T) (α : ℂ) (k : c.env) :
    c.amp (pair p t M (α • D) F) k = α • c.amp (pair p t M D F) k :=
  map_smul (slotMap c (update M t F) p k) α D

theorem scale_pair (hpt : p ≠ t) (M : Fin n → CMatrix T)
    (D F : CMatrix T) (α : ℂ) (k : c.env) :
    c.amp (pair p t M (α • D) (α • F)) k = (α^2) • c.amp (pair p t M D F) k := by
  rw [scale_first, pair_swap hpt, scale_first, pair_swap hpt.symm, smul_smul, sq]

theorem inserted_lines (hpt : p ≠ t) (h : Fin n → T × T) (k : c.env)
    (M N : T × T → CMatrix T) (e f : T × T) :
    lines c (inserted G p t M N) (pair p t h e f) k =
      c.amp (pair p t (fun i => G i (h i)) (M e) (N f)) k := by
  unfold lines
  congr 2
  funext u
  by_cases hu : u = p
  · subst u; simp [inserted]
  by_cases ht : u = t
  · subst u; simp [inserted,hu,pair_right hpt]
  simp [inserted,hu,ht,pair_other hu ht]

variable (z : T × X → ℂ) (l : L) {R : Type} (ι : R ↪ T × T)

/-- The state when the two active calls are replaced, before the bras. -/
def openings (p t : Fin n) : History c :=
  prepared c (inserted G p t (replaced T) (replaced T)) z

theorem openings_swap (hpt : p ≠ t) :
    openings c G z p t = openings c G z t p := by
  rw [openings,openings,inserted_swap G hpt]

def units (p t : Fin n) (i j : R) (a b u : T) (o : Records c) : ℂ :=
  prepared c (inserted G p t (unitSlot ι ((u,i),a)) (unitSlot ι ((b,j),u))) z (a,o.1,o.2,l,b)

theorem units_out (hpt : p ≠ t) (o : Records c) (i j : R) (a b u : T)
    (h : ¬(o.1 p = ι i ∧ o.1 t = ι j)) :
    units c G z l ι p t i j a b u o = 0 := by
  let M := inserted G p t (unitSlot ι ((u,i),a)) (unitSlot ι ((b,j),u))
  have he : lines c M o.1 o.2 = 0 := by
    by_cases hp : o.1 p = ι i
    · have ht : o.1 t ≠ ι j := fun h' => h ⟨hp,h'⟩
      exact lines_zero M t _ _ (by simp [M,inserted,unitSlot,hpt.symm,ht])
    · exact lines_zero M p _ _ (by simp [M,inserted,unitSlot,hp])
  change prepared c M z (a,o.1,o.2,l,b) = _
  rw [prepared_apply,he]
  simp

theorem slot_unit (hpt : p ≠ t) (o : Records c) (i j : R) (a b u : T)
    (hp : o.1 p = ι i) (ht : o.1 t = ι j) :
    slotState c l p t (openings c G z p t) o.1 o.2 a b u =
      β T ^ 2 * units c G z l ι p t i j a b u o := by
  rw [slotState, openings, units, prepared_apply, prepared_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [inserted_lines c G hpt, replaced_eq, replaced_eq]
  have hh := inserted_lines c G hpt o.1 o.2
    (unitSlot ι ((u,i),a)) (unitSlot ι ((b,j),u)) (ι i) (ι j)
  rw [pair_eq _ hp ht] at hh
  rw [hh, scale_pair c hpt]
  simp [unitSlot,β, mul_left_comm]

end

end QuantumSwitch.Paper.Lower.Pattern
