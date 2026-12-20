import Paper.Lower.Pattern.Amplitude

/-!
# Free variables and individual matrix units in the common record space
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

open MvPolynomial

abbrev Entry (T R : Type) := (T × R) × T
abbrev Variable (T R : Type) := Var (T × R) T
abbrev Polynomial (T R : Type) := BiPoly (T × R) T
abbrev Slot (T R : Type) := Mat (T × R) T T

variable {T R E : Type} [DecidableEq E] (ι : R ↪ E)

/-- Block i of a free rectangular matrix. -/
def block (W : Matrix (T × R) T ℂ) (i : R) : CMatrix T :=
  of fun y x => W (y,i) x

def unitSlot [DecidableEq T] (a : Entry T R) (e : E) : CMatrix T :=
  if e = ι a.1.2 then Matrix.single a.1.1 a.2 1 else 0

theorem unit_entry [DecidableEq T] (a : Entry T R) (e : E) (y x : T) :
    unitSlot ι a e y x = if e = ι a.1.2 ∧ y = a.1.1 ∧ x = a.2 then 1 else 0 := by
  by_cases h : e = ι a.1.2 <;> by_cases hy : y = a.1.1 <;> by_cases hx : x = a.2 <;>
    simp [unitSlot, h, hy, hx] <;> grind

variable [Fintype R]

def tagged (side : Entry T R → Variable T R) (e : E) : Slot T R :=
  of fun y x => ∑ i, if e = ι i then X (side ((y,i),x)) else 0

theorem tagged_in (side : Entry T R → Variable T R) (i : R) (y x : T) :
    tagged ι side (ι i) y x = X (side ((y,i),x)) := by
  classical
  simp [tagged, ι.injective.eq_iff]

theorem tagged_out (side : Entry T R → Variable T R) {e : E} (h : ∀ i, e ≠ ι i) :
    tagged ι side e = 0 := by
  ext y x : 2
  simp [tagged, h]

theorem tagged_value (W V : Matrix (T × R) T ℂ) (e : E) :
    (tagged ι Sum.inl e).map (bvalue W V) = embed ι (block W) e ∧
    (tagged ι Sum.inr e).map (bvalue W V) = embed ι (block V) e := by
  by_cases h : ∃ i, e = ι i
  · obtain ⟨i,rfl⟩ := h
    constructor <;> ext y x <;> simp [tagged_in,block]
  · have ho : ∀ i, e ≠ ι i := not_exists.mp h
    constructor <;> ext y x <;> simp [tagged_out _ _ ho,embed_zero _ _ ho]

theorem tagged_hom (e : E) (y x : T) :
    BiHom 1 0 (tagged ι Sum.inl e y x) ∧ BiHom 0 1 (tagged ι Sum.inr e y x) := by
  by_cases h : ∃ i, e = ι i
  · obtain ⟨i,rfl⟩ := h
    rw [tagged_in,tagged_in]
    exact ⟨BiHom.left_X _,BiHom.right_X _⟩
  · have ho : ∀ i, e ≠ ι i := not_exists.mp h
    rw [tagged_out _ _ ho,tagged_out _ _ ho]
    exact ⟨BiHom.zero _ _, BiHom.zero _ _⟩

variable [DecidableEq T] [DecidableEq R]

theorem tagged_diff (a : Entry T R) (e : E) :
    (tagged ι Sum.inl e).map (pderiv (.inl a)) = (unitSlot ι a e).map C ∧
    (tagged ι Sum.inr e).map (pderiv (.inr a)) = (unitSlot ι a e).map C ∧
    (tagged ι Sum.inl e).map (pderiv (.inr a)) = 0 ∧
    (tagged ι Sum.inr e).map (pderiv (.inl a)) = 0 := by
  obtain ⟨⟨b,i⟩,d⟩ := a
  by_cases h : ∃ j, e = ι j
  · obtain ⟨j,rfl⟩ := h
    refine ⟨?_,?_,?_,?_⟩ <;> ext y x : 2 <;>
      simp [tagged_in,unit_entry,Pi.single_apply,apply_ite] <;> grind
  · have ho : ∀ i, e ≠ ι i := not_exists.mp h
    refine ⟨?_,?_,?_,?_⟩ <;> ext y x : 2 <;>
      simp [tagged_out _ _ ho, unitSlot, ho]

end

end QuantumSwitch.Paper.Lower.Pattern
