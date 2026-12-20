import Paper.Lower.Coherent.Gap

/-!
# Restriction to the active Kraus supports of two opened lists
-/

namespace QuantumSwitch.Paper.Lower.Coherent

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Young
open QuantumSwitch.Young.Bell
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

open Reverse

variable {N m n : ℕ} {E K R : Type}

abbrev PairFamily (N : ℕ) (E K : Type) := Fin N → Fin N → Log N E K → ℂ

namespace Lists

variable (L : Lists N (m+1) (n+1)) (ι : R ↪ E) (d : E)

/-- A tested vector is zero unless its two vacancies are reset and all other
positions in the two lists have active labels. -/
def Supported (h : PairFamily N E K) : Prop :=
  ∀ (p : Fin (m+1)) (t : Fin (n+1)) (o : Log N E K),
    h (L.left p) (L.right t) o ≠ 0 →
    (o.1 (L.left p) = d ∧ o.1 (L.right t) = d) ∧
    (∀ i, i ≠ p → ∃ x, o.1 (L.left i) = ι x) ∧
    (∀ i, i ≠ t → ∃ x, o.1 (L.right i) = ι x)

def image (p : Fin (m+1)) (t : Fin (n+1))
    (z : L.Outside K d × Words m R × Words n R) : Log N E K :=
  L.fill z.1.val (gap ι d p z.2.1) (gap ι d t z.2.2)

theorem image_injective (p : Fin (m+1)) (t : Fin (n+1)) :
    Injective (L.image (K := K) ι d p t) :=
  L.fill_injective d (gap ι d p) (gap ι d t)

theorem Supported.located {L : Lists N (m+1) (n+1)} {ι : R ↪ E} {d : E}
    {h : PairFamily N E K} (hu : L.Supported ι d h) (p : Fin (m+1)) (t : Fin (n+1))
    (o : Log N E K) (ho : h (L.left p) (L.right t) o ≠ 0) :
    o ∈ Set.range (L.image ι d p t) := by
  obtain ⟨⟨hp,ht⟩,ha,hb⟩ := hu p t o ho
  obtain ⟨x,hx⟩ := gap_of ι d p (o.1 ∘ L.left) hp ha
  obtain ⟨y,hy⟩ := gap_of ι d t (o.1 ∘ L.right) ht hb
  refine ⟨(L.outside d o,x,y),?_⟩
  change L.fill (L.outside d o).val (gap ι d p x) (gap ι d t y) = o
  rw [← hx,← hy,L.fill_outside]

def captured (h : PairFamily N E K) : Slices (L.Outside K d) R m n :=
  fun p t => h (L.left p) (L.right t) ∘ L.image ι d p t

variable [Fintype E] [DecidableEq E] [Fintype R] [Fintype K]

theorem capture_mass {h : PairFamily N E K} (hu : L.Supported ι d h)
    (p : Fin (m+1)) (t : Fin (n+1)) :
    weight (L.captured ι d h p t) = weight (h (L.left p) (L.right t)) := by
  refine Fintype.sum_of_injective _ (L.image_injective ι d p t) _ _ ?_ (fun _ => rfl)
  intro o ho
  have hz := not_ne_iff.mp (mt (hu.located p t o) ho)
  simp [hz]

theorem capture_overlap {h : PairFamily N E K} (hu : L.Supported ι d h)
    (g : PairFamily N E K) (p : Fin (m+1)) (t : Fin (n+1)) :
    overlap (L.captured ι d h p t) (L.captured ι d g p t) =
      overlap (h (L.left p) (L.right t)) (g (L.left p) (L.right t)) := by
  refine Fintype.sum_of_injective _ (L.image_injective ι d p t) _ _ ?_ (fun _ => rfl)
  intro o ho
  have hz := not_ne_iff.mp (mt (hu.located p t o) ho)
  simp [hz]

end Lists

end

end QuantumSwitch.Paper.Lower.Coherent
